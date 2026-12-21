"""Check the pinned declarations, library axioms, manuscript tests and proof dependencies."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "docs/frozen-anchors.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*args, capture=False):
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=capture, text=True)


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def lean_probe(directory, name, source):
    path = directory / name
    path.write_text(source)
    try:
        return run("lake", "env", "lean", str(path), capture=True).stdout
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout + error.stderr) from error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="replay project modules in the Lean kernel")
    args = parser.parse_args()
    frozen = json.loads(MANIFEST.read_text())
    source = frozen["source"]
    check(digest((ROOT / source["path"]).read_bytes()) == source["sha256"], "Manuscript hash changed")
    for anchor in frozen["anchors"]:
        check(digest((ROOT / anchor["path"]).read_bytes()) == anchor["full_file_sha256"],
              f"Approved file changed: {anchor['path']}")
    main_anchor = next(a for a in frozen["anchors"] if a["id"] == "thm:main.v1")
    check(all(a["state"] == "SEALED" for a in frozen["anchors"]), "Unsealed declaration")
    sealed = (ROOT / main_anchor["path"]).read_text()
    proof_import = main_anchor["proof_import"] + "\n"
    body = main_anchor["sealed_body"]
    check(sealed.count(proof_import) == 1 and sealed.count(body) == 1, "Invalid proof seal")
    draft = sealed.replace(proof_import, "").replace(body, main_anchor["approved_draft_body"])
    check(digest(draft.encode()) == main_anchor["approved_draft_sha256"],
          "Sealed main differs from its approved draft beyond the proof and provider import")
    modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                     for p in (ROOT / "Marcinkiewicz").rglob("*.lean"))
    check("Marcinkiewicz.Main" in modules, "Missing main declaration")
    run("lake", "build", "Marcinkiewicz", "Marcinkiewicz.Main")
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        entries = frozen["anchors"]
        names = ", ".join("`" + a["export"] for a in entries)
        abi = lean_probe(directory, "Types.lean", f"""import Lean
import Marcinkiewicz.Main
open Lean Elab Command
run_cmd do
  for n in [{names}] do
    let info ← getConstInfo n
    IO.println s!"{{n}}\\t{{reprStr info.type}}"
""")
        blocks = re.split(r"^(Marcinkiewicz\.\w+)\t", abi, flags=re.MULTILINE)
        types = dict(zip(blocks[1::2], blocks[2::2]))
        for anchor in entries:
            check(digest(types[anchor["export"]].encode()) == anchor["abi_sha256"],
                  f"Elaborated type changed: {anchor['export']}")
        names = ", ".join("`" + m for m in modules)
        result = lean_probe(directory, "Library.lean", f"""import Lean
import Marcinkiewicz
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in [{names}, `Marcinkiewicz] do
    let some idx := env.getModuleIdx? mod | throwError "Library omits project module {{mod}}"
    for decl in env.header.moduleData[idx.toNat]!.constNames do
      let axioms ← collectAxioms decl
      let extra := axioms.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
      unless extra.isEmpty do throwError "{{decl}} depends on {{extra}}"
      count := count + 1
  IO.println s!"Checked axioms for {{count}} imported project declarations."
""")
        print(result.strip(), flush=True)

    # Compile the downstream tests separately from the library they exercise.
    for test in ("Manuscript", "ProofDependencies"):
        run("lake", "env", "lean", f"tests/{test}.lean")

    if args.replay:
        # LeanChecker treats a module name as a prefix and replays each matched
        # module against its own imports. Bound concurrency on large projects.
        replay_env = dict(os.environ, LEAN_NUM_THREADS="2")
        subprocess.run(["lake", "env", "leanchecker", "--verbose", "Marcinkiewicz"],
                       cwd=ROOT, env=replay_env, check=True)
    print("Approved declarations verified. The main theorem is sealed.")


if __name__ == "__main__":
    main()
