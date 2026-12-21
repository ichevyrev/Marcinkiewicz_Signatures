# A Marcinkiewicz theorem for polynomial signature cumulants

Ilya Chevyrev, Peter K. Friz and Matteo Ravot Licheri

**[Read the paper (PDF)](docs/marcinkiewicz_finite.pdf)** · [LaTeX source](marcinkiewicz_finite.tex) · [Lean statement](Marcinkiewicz/Main.lean) · [Lean proof](Marcinkiewicz/Proof/Main.lean) · [Verify the proof](#verify-the-formalisation)

The Lean 4 formalisation proves Theorem 1, which resolves the [Marcinkiewicz conjecture for expected signatures](Marcinkiewicz/Conjecture.lean).

Let $X$ be a random grouplike tensor series over a finite-dimensional real vector space, with every word coefficient integrable. Suppose its coefficientwise expectation is the tensor exponential of a tensor polynomial $A$. Then there are Lie polynomials $H_0, H_1, \ldots, H_r$ such that

$$
A = H_0 + \tfrac12\sum_{j=1}^r H_j^2.
$$

The products are concatenations. In particular, $A$ has PBW degree at most two.

## Read the proof

Read the full proof in the [manuscript (PDF)](docs/marcinkiewicz_finite.pdf).

The [proof guide](docs/proof-route.md) outlines the Lean formalisation, and the [comparison with the manuscript](docs/reviews/finite-manuscript-alignment.md) links each formalised result to its Lean statement.

The formalisation covers all numbered results through Proposition 12. The stochastic realisation in Corollary 13 is not formalised.

## Build the paper

With pdfLaTeX, Biber and latexmk installed, run the following from the repository root. The bibliography is in [bib.bib](bib.bib).

```sh
latexmk -pdf marcinkiewicz_finite.tex
```

The build produces `marcinkiewicz_finite.pdf` in the repository root. To update the copy linked above, copy the rebuilt PDF to `docs/marcinkiewicz_finite.pdf`.

## Verify the formalisation

The project uses [Lean 4.35.0](lean-toolchain) and [Mathlib at revision 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). [Lake](lakefile.toml) reads the pinned dependencies from [lake-manifest.json](lake-manifest.json).

With Git, [Elan](https://github.com/leanprover/elan) and Python 3 installed, start from a fresh copy of the repository.

```sh
git clone https://github.com/ichevyrev/Marcinkiewicz_Signatures.git
cd Marcinkiewicz_Signatures
```

From the repository root, fetch the Mathlib cache, build the library and run the checks.

```sh
lake exe cache get
lake build
python3 scripts/check_proofs.py --replay
```

The checks run locally. A successful run ends with `Approved declarations verified. The main theorem is sealed.`

The [checker](scripts/check_proofs.py) checks the manuscript hash, the files and elaborated types of the three [pinned declarations](docs/frozen-anchors.json), and the insertion of the main proof into the approved statement. It inspects the axiom dependencies of all project declarations and allows only `propext`, `Classical.choice` and `Quot.sound`. The `--replay` option also replays the project modules in the Lean kernel.

### Manuscript tests

The checker runs both test files. To run them individually after `lake build`, use

```sh
lake env lean tests/Manuscript.lean
lake env lean tests/ProofDependencies.lean
```

[Manuscript.lean](tests/Manuscript.lean) checks the shuffle identities and results 1–12, reconstructs Theorem 1 from its two inputs and proves additional steps on unitarity, the spectral sign and mean-square convergence. All 22 tests use the same axiom policy as the library.

[ProofDependencies.lean](tests/ProofDependencies.lean) follows references in Lean declaration bodies starting at Theorem 1. It checks that the proof reaches both the degree bound and the quadratic conclusion. The report marks a declaration `reached` when it finds a reference path from Theorem 1 and `separate` otherwise. Both test files live outside the library.

### Inspect the main result

To inspect the result in Lean, use the following commands.

```lean
import Marcinkiewicz

#check Marcinkiewicz.polynomial_signature_cumulant
#check Marcinkiewicz.polynomial_signature_cumulant_mem_lie_add_lie_mul
#check Marcinkiewicz.FiniteCutoff.angular_comparison
#print axioms Marcinkiewicz.polynomial_signature_cumulant
```

## Errata and deviations

The [comparison notes](docs/ERRATA-AND-DEVIATIONS.md) describe differences in proof and scope. There are no known errata affecting Theorem 1.

## Licence

The Lean formalisation, tests, verification scripts and accompanying technical documentation are licensed under the [Apache License 2.0](LICENSE).

The manuscript, including its [LaTeX source](marcinkiewicz_finite.tex) and [PDF](docs/marcinkiewicz_finite.pdf), is licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](LICENSE-MANUSCRIPT).
