module

public import Marcinkiewicz.CollectiveMoments
public import Marcinkiewicz.NonnormalLimit
public import Mathlib.Topology.Algebra.MvPolynomial

/-! # Bounds for the maximum of a collective symbol -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

variable {ι d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem meanTensorDensity_commute_collectivePolynomial (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (H : ι → Matrix d d ℂ) (p : MvPolynomial ι ℝ) (n : ℕ) :
    Commute (meanTensorDensity ν n) (symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial m c =>
    rw [symmetrisedMatrixPolynomial_monomial, symmetrisedMatrixProduct]
    apply Commute.smul_right
    apply Commute.smul_right
    apply Commute.list_sum_right
    rintro B hB
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hB
    apply Commute.list_prod_right
    rintro Z hZ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hZ
    exact (meanTensorDensity_commute_collective ν hν n (H i)).smul_right _

/-- This bound uses only the one-site values and holds for all large tensor powers. -/
theorem exists_eventually_norm_collectivePolynomial_le [Fintype ι] (H : ι → Matrix d d ℂ)
    (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ) :
    ∃ R : ℝ, ∀ᶠ n : ℕ in atTop, ‖symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p‖ ≤ R := by
  let : CompactSpace (densityMatrices d) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices d)
  let f (T : densityMatrices d) := MvPolynomial.eval (stateCoords H T.val) p
  have hf : Continuous f := p.continuous_eval.comp ((continuous_stateCoords H).comp continuous_subtype_val)
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨M+1, eventually_norm_collectivePolynomial_le H hH p (fun T hT => hM (mem_range_self (⟨T, hT⟩ : densityMatrices d))) zero_lt_one⟩

theorem eventually_real_smul_collectivePolynomial_le [Fintype ι] (H : ι → Matrix d d ℂ)
    (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ) (a : ℝ) {b : ℝ}
    (hb : sSup (range fun T : densityMatrices d => a * MvPolynomial.eval (stateCoords H T.val) p) < b) :
    ∀ᶠ n : ℕ in atTop, a • symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p ≤
      b • (1 : Matrix (Sites d n) (Sites d n) ℂ) := by
  let : CompactSpace (densityMatrices d) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices d)
  let f (T : densityMatrices d) := a * MvPolynomial.eval (stateCoords H T.val) p
  have hf : Continuous f := continuous_const.mul (p.continuous_eval.comp
    ((continuous_stateCoords H).comp continuous_subtype_val))
  let m := sSup (range f)
  have he : ∀ T ∈ densityMatrices d, MvPolynomial.eval (stateCoords H T) (a • p) ≤ m := by
    intro T hT
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    exact le_csSup (isCompact_range hf).bddAbove (mem_range_self (⟨T,hT⟩ : densityMatrices d))
  have hl := eventually_collectivePolynomial_le H hH (a • p) he (sub_pos.mpr (show m < b from hb))
  simpa only [map_smul, show m+(b-m)=b by ring] using hl

/-- A norm-vanishing sequence of arbitrary complex matrices has spectral abscissa zero in the limit. -/
theorem tendsto_spectralAbscissa_of_norm_zero {D : ℕ → Type*} [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)] (E : ∀ n, Matrix (D n) (D n) ℂ)
    (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0)) :
    Tendsto (fun n => sSup (Complex.re '' spectrum ℂ (E n))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => -‖E n‖) (h := fun n => ‖E n‖)
    (by simpa using hE.neg) hE
  · intro n
    obtain ⟨z, hz, he⟩ := (isGreatest_sSup_matrix_spectrum (E n) Complex.continuous_re).1
    dsimp only
    rw [← he]
    exact (abs_le.mp ((Complex.abs_re_le_norm z).trans (spectrum.norm_le_norm_of_mem hz))).1
  · intro n
    obtain ⟨z, hz, he⟩ := (isGreatest_sSup_matrix_spectrum (E n) Complex.continuous_re).1
    dsimp only
    rw [← he]
    exact (Complex.re_le_norm z).trans (spectrum.norm_le_norm_of_mem hz)

end Marcinkiewicz.FiniteCutoff
