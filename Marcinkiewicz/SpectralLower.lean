module

public import Marcinkiewicz.ConjugationExpectation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.NoncommRing

/-! # Lower spectral bound for an expected matrix and its conjugation map

Centering a random conjugation about its mean gives a positive semidefinite
covariance term. Iterating this order inequality controls the powers of the
mean matrix by the powers of the conjugation map.
-/

public section

open MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology ENNReal

namespace Marcinkiewicz


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- An eigenvector for an operator remains an eigenvector for its exponential. -/
theorem exp_apply_eigenvector {C : E →L[ℂ] E} {c : ℂ} {v : E}
    (hv : Module.End.HasEigenvector C.toLinearMap c v) :
    (NormedSpace.exp C) v = Complex.exp c • v := by
  have he := (ContinuousLinearMap.apply ℂ E v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) C)
  have hc := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  rw [← Complex.exp_eq_exp_ℂ] at hc
  apply HasSum.unique he
  refine hc.congr_fun (fun n => ?_)
  change (n.factorial : ℂ)⁻¹ • ((C^n) v) = ((n.factorial : ℂ)⁻¹ • c ^ n) • v
  have hp : (C ^ n) v = c ^ n • v := by
    change ((C ^ n).toLinearMap) v = _
    rw [ContinuousLinearMap.toLinearMap_pow, hv.pow_apply]
  rw [hp, smul_smul]
  rfl

/-- Finite-dimensional spectral mapping for the endomorphism exponential. -/
theorem exists_exp_eq_of_mem_spectrum_exp [FiniteDimensional ℂ E] (C : E →L[ℂ] E)
    {z : ℂ} (hz : z ∈ spectrum ℂ (NormedSpace.exp C)) :
    ∃ c ∈ spectrum ℂ C, Complex.exp c = z := by
  let F := NormedSpace.exp C
  let e := (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm
  have hs : z ∈ spectrum ℂ (e F) := by rwa [AlgEquiv.spectrum_eq]
  let S := Module.End.eigenspace (e F) z
  have : Nontrivial S :=
    Submodule.nontrivial_iff_ne_bot.mpr (Module.End.HasEigenvalue.of_mem_spectrum hs)
  have hcomm : Commute (e F) (e C) := ((Commute.refl C).exp_left).map e
  have hinv : ∀ x ∈ S, (e C) x ∈ S := Module.End.mapsTo_genEigenspace_of_comm hcomm z 1
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue ((e C).restrict hinv)
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have hvec : Module.End.HasEigenvector C.toLinearMap c (v : E) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
      fun hv0 => hv.2 (Subtype.ext hv0)⟩
  have hcC : c ∈ spectrum ℂ (e C) := Module.End.HasEigenvalue.mem_spectrum (Module.End.HasUnifEigenvector.hasUnifEigenvalue hvec)
  rw [AlgEquiv.spectrum_eq] at hcC
  refine ⟨c,hcC, smul_left_injective ℂ hvec.2 ?_⟩
  exact (exp_apply_eigenvector hvec).symm.trans (Module.End.mem_eigenspace_iff.mp v.property)

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem mean_conjugation_le (Y : Ω → Matrix d d ℂ) (hY : Integrable Y μ)
    (T : Matrix d d ℂ) (hT : 0 ≤ T) (hYT : Integrable (fun ω => Y ω * T * star (Y ω)) μ) :
    (∫ ω, Y ω ∂μ) * T * star (∫ ω, Y ω ∂μ) ≤ ∫ ω, Y ω * T * star (Y ω) ∂μ := by
  let M := ∫ ω, Y ω ∂μ
  let S := (starL' ℝ (A := Matrix d d ℂ)).toContinuousLinearMap
  have hstar : Integrable (fun ω => star (Y ω)) μ := S.integrable_comp hY
  have imean : ∫ ω, star (Y ω) ∂μ = star M := S.integral_comp_comm hY
  have h1 : Integrable (fun ω => Y ω * (T * star M)) μ :=
    ((ContinuousLinearMap.mul ℝ _).flip (T * star M)).integrable_comp hY
  have h2 : Integrable (fun ω => (M*T) * star (Y ω)) μ :=
    (ContinuousLinearMap.mul ℝ _ (M*T)).integrable_comp hstar
  have hpos : 0 ≤ ∫ ω, (Y ω - M) * T * star (Y ω - M) ∂μ :=
    integral_nonneg fun ω => star_right_conjugate_nonneg hT _
  have expand (ω : Ω) : (Y ω - M) * T * star (Y ω - M) =
      Y ω * T * star (Y ω) - Y ω * (T * star M) - (M*T) * star (Y ω) + M*T*star M := by
    rw [star_sub]
    noncomm_ring
  simp_rw [expand] at hpos
  have splitAdd := integral_add ((hYT.sub h1).sub h2)
    (integrable_const (μ := μ) (M*T*star M))
  have splitSub := integral_sub (hYT.sub h1) h2
  simp only [Pi.sub_apply] at splitAdd splitSub
  rw [splitAdd, splitSub, integral_sub hYT h1, integral_mul_const_of_integrable hY,
    integral_const_mul_of_integrable hstar, imean, integral_const, probReal_univ, one_smul] at hpos
  change M*T*star M ≤ _
  change 0 ≤ _ - M * (T * star M) - M*T*star M + M*T*star M at hpos
  simpa only [← mul_assoc, sub_add_cancel, sub_nonneg] using hpos

/-- The expected conjugation map has spectral radius at least the squared
spectral radius of the expected matrix. -/
theorem spectralRadius_sq_le_conjugation [Nonempty d]
    (Y : Ω → Matrix d d ℂ) (hY : Integrable Y μ)
    (F : Matrix d d ℂ →L[ℂ] Matrix d d ℂ)
    (hF : ∀ T, Integrable (fun ω => Y ω * T * star (Y ω)) μ ∧
      (∫ ω, Y ω * T * star (Y ω) ∂μ) = F T) :
    spectralRadius ℂ (∫ ω, Y ω ∂μ) ^ 2 ≤ spectralRadius ℂ F := by
  let M := ∫ ω, Y ω ∂μ
  have mono : Monotone F := by
    intro S T h
    rw [← sub_nonneg, ← map_sub, ← (hF (T-S)).2]
    exact integral_nonneg fun ω => star_right_conjugate_nonneg (sub_nonneg.mpr h) _
  have power (n : ℕ) : M^n * star (M^n) ≤ (F^n) 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hP : 0 ≤ M^n * star (M^n) := mul_star_self_nonneg _
      have h := (mean_conjugation_le Y hY _ hP (hF _).1).trans_eq (hF _).2
      calc
        _ = M * (M^n * star (M^n)) * star M := by rw [pow_succ', star_mul]; simp [mul_assoc]
        _ ≤ F (M^n * star (M^n)) := h
        _ ≤ F ((F^n) 1) := mono ih
        _ = _ := by rw [pow_succ']; rfl
  have bound (n : ℕ) : ‖M ^ n‖ ^ 2 ≤ ‖F ^ n‖ := by
    calc
      _ = ‖M^n * star (M^n)‖ := by rw [CStarRing.norm_self_mul_star, sq]
      _ ≤ ‖(F^n) (1 : Matrix d d ℂ)‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg (power n) (mul_star_self_nonneg _)
      _ ≤ _ := by simpa using (F^n).le_opNorm (1 : Matrix d d ℂ)
  apply le_of_tendsto_of_tendsto'
    (((ENNReal.continuous_pow 2).tendsto _).comp (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M))
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius F)
  intro n
  change ENNReal.ofReal (‖M^n‖ ^ (1 / n : ℝ)) ^ 2 ≤ ENNReal.ofReal (‖F^n‖ ^ (1 / n : ℝ))
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_pow_comm (norm_nonneg _) ]
  exact Real.rpow_le_rpow (sq_nonneg _) (bound n) (by positivity)


/-- A bound between the spectral radii of two exponentials gives a bound between
the real parts of an arbitrary spectral value and a maximal one. -/
theorem exists_two_mul_re_le_of_spectralRadius_exp_sq_le
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [Nontrivial E] [FiniteDimensional ℂ E] (P : B) (C : E →L[ℂ] E)
    (h : spectralRadius ℂ (NormedSpace.exp P) ^ 2 ≤ spectralRadius ℂ (NormedSpace.exp C))
    {z : ℂ} (hz : z ∈ spectrum ℂ P) : ∃ c ∈ spectrum ℂ C, 2 * z.re ≤ c.re := by
  obtain ⟨y, hy, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius (NormedSpace.exp C)
  obtain ⟨c, hc, rfl⟩ := exists_exp_eq_of_mem_spectrum_exp C hy
  have hexp : Complex.exp z ∈ spectrum ℂ (NormedSpace.exp P) := by
    simpa only [Complex.exp_eq_exp_ℂ] using spectrum.exp_mem_exp P hz
  have hl : (‖Complex.exp z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (NormedSpace.exp P) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le _ hexp le_rfl
  have hnorm := (pow_le_pow_left' hl 2).trans (h.trans_eq hr.symm)
  have hrnorm : ‖Complex.exp z‖ ^ 2 ≤ ‖Complex.exp c‖ := by exact_mod_cast hnorm
  rw [Complex.norm_exp, Complex.norm_exp, sq, ← Real.exp_add, Real.exp_le_exp] at hrnorm
  exact ⟨c, hc, by simpa [two_mul] using hrnorm⟩

/-- Each spectral value of the matrix evaluation has real part at most half
the maximal real part of a spectral value of the two-sided action. -/
theorem exists_two_mul_re_le_tensorMatrixAction
    {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nonempty d]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] Matrix d d ℂ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (TensorAlgebra.lift ℝ N A)) :
    ∃ c ∈ spectrum ℂ (tensorMatrixAction N A), 2 * z.re ≤ c.re := by
  let Y := fun ω => ∑' w : List ι, X ω w • (w.map (fun i => N (b i))).prod
  let C := LinearMap.toContinuousLinearMap (tensorMatrixAction N A)
  have hY : Integrable Y μ :=
    (random_word_evaluation b A X hg hi he (fun i => N (b i))).2.1.integrable (by norm_num)
  have h := spectralRadius_sq_le_conjugation Y hY (NormedSpace.exp C)
    (integral_conjugation_eq_exp b A X hg hi he N)
  have hmean : (∫ ω, Y ω ∂μ) = NormedSpace.exp (TensorAlgebra.lift ℝ N A) :=
    integral_word_evaluation_eq_exp b A X hg hi he N
  rw [hmean] at h
  obtain ⟨c, hc, hbound⟩ := exists_two_mul_re_le_of_spectralRadius_exp_sq_le _ C h hz
  let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix d d ℂ)
  have hspec : spectrum ℂ C = spectrum ℂ (tensorMatrixAction N A) := AlgEquiv.spectrum_eq e _
  exact ⟨c, hspec ▸ hc, hbound⟩

end Marcinkiewicz
