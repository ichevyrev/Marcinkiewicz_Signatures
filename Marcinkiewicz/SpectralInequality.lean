module

public import Marcinkiewicz.SpectralUpper
public import Marcinkiewicz.ConePerron
public import Marcinkiewicz.SpectralContinuity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Spectral inequalities for matrix evaluations of polynomial cumulants -/

public section

open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal ComplexOrder

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

variable {V d ι Ω : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- Evaluation of a finite tensor polynomial varies continuously when the generators
are dilated by a common real scalar. -/
theorem continuous_lift_smul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (N : V →ₗ[ℝ] B) (A : TensorAlgebra ℝ V) :
    Continuous (fun r : ℝ => TensorAlgebra.lift ℝ (r • N) A) := by
  induction A using TensorAlgebra.induction with
  | algebraMap a => simpa only [AlgHom.commutes] using
                      (continuous_const : Continuous (fun _ : ℝ => algebraMap ℝ B a))
  | ι v =>
    simp only [TensorAlgebra.lift_ι_apply, LinearMap.smul_apply]
    exact continuous_id.smul continuous_const
  | add A B hA hB => simpa only [map_add, Pi.add_def] using hA.add hB
  | mul A B hA hB => simpa only [map_mul, Pi.mul_def] using hA.mul hB

theorem continuous_tensorMatrixAction_smul (N : V →ₗ[ℝ] Matrix d d ℂ) (A : TensorAlgebra ℝ V) :
    Continuous (fun r : ℝ => LinearMap.toContinuousLinearMap (tensorMatrixAction (r • N) A)) := by
  let M := Matrix d d ℂ
  let e := (Module.End.toContinuousLinearMap (𝕜 := ℂ) M).restrictScalars ℝ
  let P := e.toLinearMap.comp (matrixAction.toLinearMap.comp N)
  have he (r : ℝ) : TensorAlgebra.lift ℝ (r • P) = e.toAlgHom.comp (tensorMatrixAction (r • N)) := by
    apply TensorAlgebra.hom_ext
    ext1 v
    simp [P, tensorMatrixAction]
  have h := continuous_lift_smul P A
  simp only [he, AlgHom.comp_apply] at h
  exact h

/-- The trace-dual matrix depends complex-linearly and continuously on the operator. -/
theorem continuous_traceDualOne :
    Continuous (fun C : Matrix d d ℂ →L[ℂ] Matrix d d ℂ => traceDualOne C.toLinearMap) := by
  let L : (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) →ₗ[ℂ] Matrix d d ℂ :=
    { toFun := fun C => traceDualOne C.toLinearMap
      map_add' := fun C D => by ext; simp [traceDualOne]
      map_smul' := fun a C => by ext; simp [traceDualOne] }
  exact L.continuous_of_finiteDimensional

private theorem toReal_spectralRadius_exp_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] [FiniteDimensional ℂ E] (C : E →L[ℂ] E) :
    0 < (spectralRadius ℂ (NormedSpace.exp C)).toReal := by
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ C
  have hexp : Complex.exp z ∈ spectrum ℂ (NormedSpace.exp C) := by
    simpa only [Complex.exp_eq_exp_ℂ] using spectrum.exp_mem_exp C hz
  have h : (‖Complex.exp z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (NormedSpace.exp C) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le _ hexp le_rfl
  obtain ⟨y, -, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius (NormedSpace.exp C)
  have h' := ENNReal.toReal_mono (hr ▸ ENNReal.coe_ne_top) h
  exact (norm_pos_iff.mpr (Complex.exp_ne_zero z)).trans_le h'

variable [FiniteDimensional ℝ V] [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Every spectral value of the two-sided action is bounded in real part by a
spectral value of its Hermitian trace-dual matrix. -/
theorem exists_re_le_traceDualOne
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] Matrix d d ℂ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (tensorMatrixAction N A)) :
    ∃ a ∈ spectrum ℂ (traceDualOne (tensorMatrixAction N A)), z.re ≤ a.re := by
  let C := fun r : ℝ => LinearMap.toContinuousLinearMap (tensorMatrixAction (r • N) A)
  let H := fun r : ℝ => traceDualOne (tensorMatrixAction (r • N) A)
  have hA := scalar_eq_zero_of_expected_exp b A X (hg.mono fun _ h => h.1) he
  have hd := dense_tensorMatrixAction_nonresonance b A hA N nonzeroExpPeriods
    countable_nonzeroExpPeriods zero_notMem_nonzeroExpPeriods
  have hc : Continuous C := continuous_tensorMatrixAction_smul N A
  have hb : Continuous H := continuous_traceDualOne.comp hc
  have hp (r : ℝ) (hr : ∀ δ ∈ nonzeroExpPeriods, ∀ z ∈ spectrum ℂ (tensorMatrixAction (r • N) A),
      z + δ ∉ spectrum ℂ (tensorMatrixAction (r • N) A)) (y : ℂ) (hy : y ∈ spectrum ℂ (C r)) :
      ∃ a ∈ spectrum ℂ (H r), y.re ≤ a.re := by
    let F := NormedSpace.exp (C r)
    have hF (T : Matrix d d ℂ) (hT : 0 ≤ T) : 0 ≤ F T := by
      rw [show F T = _ from (integral_conjugation_eq_exp b A X hg hi he (r • N) T).2.symm]
      exact integral_nonneg fun ω => star_right_conjugate_nonneg hT _
    obtain ⟨T, hT, htr, ht⟩ := exists_posSemidef_eigenmatrix_of_spectralRadius F hF (toReal_spectralRadius_exp_pos (C r))
    rw [ContinuousLinearMap.spectrum_eq] at hy
    exact exists_re_le_traceDualOne_of_perron _ A hr T hT htr ht hy
  have hz' : z ∈ spectrum ℂ (C 1) := by
    rw [ContinuousLinearMap.spectrum_eq]
    simpa [C] using hz
  simpa [H] using exists_mem_spectrum_le_of_dense hc hb Complex.continuous_re Complex.continuous_re
    hd hp 1 hz'

/-- Both spectral inequalities in Proposition `prop:exact`. The real spectral
maximum on the right is the largest eigenvalue of the Hermitian trace-dual
matrix. -/
theorem spectral_inequalities
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] Matrix d d ℂ) :
    let B := TensorAlgebra.lift ℝ N A
    let C := tensorMatrixAction N A
    let H := traceDualOne C
    H.IsHermitian ∧
      2 * sSup (Complex.re '' spectrum ℂ B) ≤ sSup (Complex.re '' spectrum ℂ C) ∧
        sSup (Complex.re '' spectrum ℂ C) ≤ sSup (Complex.re '' spectrum ℂ H) := by
  let B := TensorAlgebra.lift ℝ N A
  let C := tensorMatrixAction N A
  let H := traceDualOne C
  have hb := isGreatest_sSup_matrix_spectrum B Complex.continuous_re
  have hh := isGreatest_sSup_matrix_spectrum H Complex.continuous_re
  have hc : IsGreatest (Complex.re '' spectrum ℂ C) (sSup (Complex.re '' spectrum ℂ C)) := by
    let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix d d ℂ)
    have h := ((spectrum.isCompact (e C)).image Complex.continuous_re).isGreatest_sSup
      ((spectrum.nonempty (e C)).image Complex.re)
    simpa only [AlgEquiv.spectrum_eq] using h
  refine ⟨isHermitian_traceDualOne _ (tensorMatrixAction_conjTranspose N A), ?_, ?_⟩
  · obtain ⟨z, hz, heq⟩ := hb.1
    obtain ⟨c, hcs, hl⟩ := exists_two_mul_re_le_tensorMatrixAction b A X hg hi he N hz
    exact heq ▸ hl.trans (hc.2 ⟨c, hcs, rfl⟩)
  · obtain ⟨z, hz, heq⟩ := hc.1
    obtain ⟨a, ha, hu⟩ := exists_re_le_traceDualOne b A X hg hi he N hz
    exact heq ▸ hu.trans (hh.2 ⟨a, ha, rfl⟩)

end Marcinkiewicz
