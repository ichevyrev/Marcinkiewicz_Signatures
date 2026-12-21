import Lean
import Marcinkiewicz

/-! # References in the proof of Theorem 1

Walk the elaborated declaration bodies. An edge records a syntactic reference
(including one in a type annotation inside a body). Imports alone add no edges.
Use the report alongside the statement tests in Manuscript.lean.
-/

open Lean Elab Command
open Marcinkiewicz Marcinkiewicz.FiniteCutoff

run_cmd do
  let env ← getEnv
  let mut own : NameSet := {}
  for mod in env.header.moduleNames do
    if (`Marcinkiewicz).isPrefixOf mod then
      let some i := env.getModuleIdx? mod | throwError "Missing module {mod}"
      for name in env.header.moduleData[i.toNat]!.constNames do
        own := own.insert name

  -- Keep full names, including private and generated declarations, during the walk.
  let mut graph : Std.HashMap Name (Array Name) := {}
  for name in own do
    let info ← getConstInfo name
    let some body := info.value? (allowOpaque := true) | continue
    graph := graph.insert name (body.getUsedConstants.filter own.contains)

  let root := ``polynomial_signature_cumulant
  let mut todo := #[root]
  let mut reached : Std.HashSet Name := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if reached.contains name then continue
    reached := reached.insert name
    todo := todo ++ graph.getD name #[]

  -- Check that the proof uses the two inputs in the assembly described in the README.
  for name in [``mem_filtration_two_of_expected_exp,
      ``polynomial_signature_cumulant_of_mem_filtration_two] do
    unless reached.contains name do
      throwError "The proof of {root} no longer reaches {name}"

  IO.println s!"Inspected {graph.size} project bodies. Theorem 1 reaches {reached.size} project names."
  let selected := [
    ``first_and_second_moments, ``ae_unitary_word_evaluation,
    ``exists_posSemidef_eigenmatrix_of_spectralRadius, ``spectral_inequalities,
    ``spectralAbscissa_lift_le_zero_of_skew, ``re_le_zero_of_exp_eq_integral_unitary,
    ``collectivePolynomial_upper_bounds, ``eventually_collectivePolynomial_le,
    ``Measurement.exists_symmetrisedPolynomial_sub_empirical_bound, ``moments_of_mixture,
    ``norm_productState_word_sub_le, ``tendsto_meanTensorDensity_polynomial_pow,
    ``collective_spectral_limit, ``tendsto_spectralAbscissa_collective_subseq,
    ``exists_separating_real_tuple, ``exists_separating_pure_imaginary_tuple,
    ``exists_degree_contracting_real_tuple, ``exists_degree_contracting_tuple,
    ``norm_symmetric_substitution_error_le, `Marcinkiewicz.FiniteCutoff.norm_collective_substitution_le,
    ``angular_comparison, ``quadratic_symbol_nonneg]
  for name in selected do
    let some full := graph.keys.find? (fun n => privateToUserName n == name)
      | throwError "Missing declaration body for {name}"
    let status := if reached.contains full then "reached" else "separate"
    IO.println s!"{status}  {name}"
