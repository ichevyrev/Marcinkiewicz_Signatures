module

public import Marcinkiewicz.ExponentialEigenspace
public import Marcinkiewicz.SpectralFamily
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The trace bound at a nonresonant matrix evaluation

A trace-one positive eigenmatrix for the Perron eigenvalue of the exponential
is an eigenmatrix for its generator when the spectrum avoids nonzero exponential
periods. Its trace pairing with the dual action on the identity is bounded
above by the largest eigenvalue of that Hermitian matrix.
-/

public section

namespace Marcinkiewicz

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

variable {d V : Type*} [Fintype d] [DecidableEq d]

/-- The matrix representing `T ↦ trace (C T)` under the bilinear trace pairing. -/
@[expose] def traceDualOne (C : Module.End ℂ (Matrix d d ℂ)) : Matrix d d ℂ :=
  fun i j => (C (Matrix.single j i 1)).trace

theorem trace_eq_traceDualOne_mul (C : Module.End ℂ (Matrix d d ℂ)) (T : Matrix d d ℂ) :
    (C T).trace = (traceDualOne C * T).trace := by
  have h (i j : d) : Matrix.single i j (T i j) = T i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single T]
  simp only [map_sum, Matrix.trace_sum, h, map_smul, Matrix.trace_smul, smul_eq_mul]
  change _ = ∑ i, ∑ j, (C (Matrix.single j i 1)).trace * T j i
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem isHermitian_traceDualOne (C : Module.End ℂ (Matrix d d ℂ))
    (hC : ∀ T, (C T).conjTranspose = C T.conjTranspose) : (traceDualOne C).IsHermitian := by
  ext i j
  change star (C (Matrix.single i j 1)).trace = (C (Matrix.single j i 1)).trace
  rw [← Matrix.trace_conjTranspose, hC, Matrix.conjTranspose_single, star_one]

/-- A trace-one positive matrix averages the eigenvalues of a Hermitian observable. -/
theorem exists_re_trace_mul_le_eigenvalue [Nonempty d] {H T : Matrix d d ℂ}
    (hH : H.IsHermitian) (hT : T.PosSemidef) (htr : T.trace = 1) :
    ∃ a ∈ spectrum ℂ H, (H * T).trace.re ≤ a.re := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  let a := hH.eigenvalues i
  have hspec : a ∈ spectrum ℝ H := hH.spectrum_real_eq_range_eigenvalues.symm ▸ ⟨i, rfl⟩
  have hle : H ≤ algebraMap ℝ (Matrix d d ℂ) a := by
    apply le_algebraMap_of_spectrum_le _ (show IsSelfAdjoint H from hH)
    intro x hx
    obtain ⟨j, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hi j (Finset.mem_univ _)
  have trace_pos {P : Matrix d d ℂ} (hP : 0 ≤ P) : 0 ≤ (P * T).trace := by
    obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.nonneg
    rw [hU, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact ((Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same U).trace_nonneg
  have hpos := (Complex.nonneg_iff.mp (trace_pos (sub_nonneg.mpr hle))).1
  rw [sub_mul, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Matrix.trace_smul, htr] at hpos
  refine ⟨↑a, (spectrum.algebraMap_mem_iff ℂ).mpr hspec, ?_⟩
  simpa [sub_nonneg] using hpos

/-- The nonzero periods of the complex exponential. -/
def nonzeroExpPeriods : Set ℂ := {δ | (∃ n : ℤ, δ = n * (2 * Real.pi * Complex.I)) ∧ δ ≠ 0}

theorem countable_nonzeroExpPeriods : nonzeroExpPeriods.Countable :=
  (Set.countable_range (fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I))).mono
    fun _ h => h.1.imp fun _ he => he.symm

theorem zero_notMem_nonzeroExpPeriods : 0 ∉ nonzeroExpPeriods := fun h => h.2 rfl

theorem exp_injOn_spectrum_of_nonresonance {S : Set ℂ}
    (h : ∀ δ ∈ nonzeroExpPeriods, ∀ z ∈ S, z + δ ∉ S) : Set.InjOn Complex.exp S := by
  intro x hx y hy he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  by_contra hne
  have hn0 : (n : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    intro hz
    simp [hz] at hn
    exact hne hn
  exact h _ ⟨⟨n, rfl⟩, hn0⟩ y hy (hn ▸ hx)


/-- At a nonresonant evaluation, a trace-one positive Perron eigenmatrix of the
exponential gives the upper spectral bound of Proposition `prop:exact`. -/
theorem exists_re_le_traceDualOne_of_perron [Nonempty d] [AddCommGroup V] [Module ℝ V]
    (N : V →ₗ[ℝ] Matrix d d ℂ) (A : TensorAlgebra ℝ V)
    (hnr : ∀ δ ∈ nonzeroExpPeriods, ∀ z ∈ spectrum ℂ (tensorMatrixAction N A),
      z + δ ∉ spectrum ℂ (tensorMatrixAction N A))
    (T : Matrix d d ℂ) (hT : T.PosSemidef) (htr : T.trace = 1)
    (hperron : let C := LinearMap.toContinuousLinearMap (tensorMatrixAction N A)
      (NormedSpace.exp C) T = ((spectralRadius ℂ (NormedSpace.exp C)).toReal : ℂ) • T)
    {z : ℂ} (hz : z ∈ spectrum ℂ (tensorMatrixAction N A)) :
    ∃ a ∈ spectrum ℂ (traceDualOne (tensorMatrixAction N A)), z.re ≤ a.re := by
  let C := LinearMap.toContinuousLinearMap (tensorMatrixAction N A)
  let F := NormedSpace.exp C
  let r := (spectralRadius ℂ F).toReal
  have hs : spectrum ℂ C = spectrum ℂ (tensorMatrixAction N A) :=
    ContinuousLinearMap.spectrum_eq
  have hT0 : T ≠ 0 := by
    rintro rfl
    simp at htr
  have hvec : Module.End.HasEigenvector F.toLinearMap (r : ℂ) T :=
    ⟨Module.End.mem_eigenspace_iff.mpr hperron, hT0⟩
  have hmem : (r : ℂ) ∈ spectrum ℂ F := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact hvec.hasUnifEigenvalue.mem_spectrum
  obtain ⟨c, hc, hce⟩ := exists_exp_eq_of_mem_spectrum_exp C hmem
  have inj := exp_injOn_spectrum_of_nonresonance hnr
  have hreal : (c.re : ℂ) = c := by
    apply Complex.conj_eq_iff_re.mp
    apply inj (conj_mem_spectrum_tensorMatrixAction N A (hs ▸ hc)) (hs ▸ hc)
    change Complex.exp ((starRingEnd ℂ) c) = Complex.exp c
    rw [Complex.exp_conj, hce, Complex.conj_ofReal]
  have hgen : (tensorMatrixAction N A) T = (c.re : ℂ) • T := by
    rw [hreal]
    apply Module.End.mem_eigenspace_iff.mp
    change T ∈ Module.End.eigenspace C.toLinearMap c
    rw [← eigenspace_exp_of_unique C c (fun y hy he => inj (hs ▸ hy) (hs ▸ hc) he), hce]
    exact hvec.1
  have hdual := isHermitian_traceDualOne _ (tensorMatrixAction_conjTranspose N A)
  obtain ⟨a, ha, hca⟩ := exists_re_trace_mul_le_eigenvalue hdual hT htr
  rw [← trace_eq_traceDualOne_mul, hgen, Matrix.trace_smul, htr, smul_eq_mul, mul_one] at hca
  refine ⟨a, ha, le_trans ?_ hca⟩
  have hze : Complex.exp z ∈ spectrum ℂ F := by
    rw [Complex.exp_eq_exp_ℂ]
    exact spectrum.exp_mem_exp C (hs.symm ▸ hz)
  have hnorm : (‖Complex.exp z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ F := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le _ hze le_rfl
  obtain ⟨y, -, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius F
  have hnr' : ‖Complex.exp z‖ ≤ r := by
    change _ ≤ (spectralRadius ℂ F).toReal
    simpa only [ENNReal.coe_toReal, coe_nnnorm] using
      ENNReal.toReal_mono (hr ▸ ENNReal.coe_ne_top) hnorm
  have hcr : Real.exp c.re = r := by
    simpa only [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ r from ENNReal.toReal_nonneg)] using congrArg norm hce
  rw [Complex.norm_exp, ← hcr, Real.exp_le_exp] at hnr'
  exact hnr'

end Marcinkiewicz
