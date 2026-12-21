module

public import Marcinkiewicz.CutoffInvariantLaw
public import Marcinkiewicz.CollectiveCutoff
public import Marcinkiewicz.DensityMatrices
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Invariant tensor-power density matrices -/

@[expose] public section

open Set MeasureTheory

namespace Marcinkiewicz.FiniteCutoff

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Unitary conjugation preserves the compact convex set of density matrices. -/
noncomputable def conjDensity (u : unitary (Matrix d d ℂ)) (T : densityMatrices d) :
    densityMatrices d := ⟨u.val * T.val * star u.val, by
  refine ⟨star_right_conjugate_nonneg T.property.1 _, ?_⟩
  rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem u.property, one_mul]
  exact T.property.2⟩

theorem continuous_conjDensity :
    Continuous (Function.uncurry (conjDensity (d := d))) := by
  unfold Function.uncurry conjDensity
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst).star

theorem conjDensity_one (T : densityMatrices d) : conjDensity 1 T = T := by
  apply Subtype.ext
  simp [conjDensity]

theorem conjDensity_mul (u v : unitary (Matrix d d ℂ)) (T : densityMatrices d) :
    conjDensity (u*v) T = conjDensity u (conjDensity v T) := by
  apply Subtype.ext
  simp [conjDensity, mul_assoc]

/-- A concrete invariant probability law giving positive mass to every
nonempty relatively open set of density matrices. -/
theorem exists_invariant_density_law [Nonempty d] :
    ∃ ν : Measure (densityMatrices d), IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧
      ∀ u : unitary (Matrix d d ℂ), MeasurePreserving (conjDensity u) ν ν := by
  have : Nonempty (densityMatrices d) := by
    refine ⟨⟨(Fintype.card d : ℝ)⁻¹ • 1, smul_nonneg (by positivity) zero_le_one, ?_⟩⟩
    simp [Matrix.trace_smul, Matrix.trace_one, Fintype.card_ne_zero]
  let : CompactSpace (unitary (Matrix d d ℂ)) := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_unitary (isBounded_iff_forall_norm_le.mpr
      ⟨1, fun U hU => (CStarRing.norm_coe_unitary (⟨U,hU⟩ : unitary (Matrix d d ℂ))).le⟩))
  exact exists_invariant_probability_fullSupport (G := unitary (Matrix d d ℂ)) conjDensity continuous_conjDensity conjDensity_one
    conjDensity_mul

omit [Fintype d] in
theorem continuous_tensorPower (n : ℕ) :
    Continuous (fun X : Matrix d d ℂ => tensorPower X n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    apply continuous_matrix
    intro i j
    exact ((continuous_apply_apply i.1 j.1).comp ih).mul (continuous_apply_apply i.2 j.2)

theorem tensorPower_mul (X Y : Matrix d d ℂ) (n : ℕ) :
    tensorPower (X*Y) n = tensorPower X n * tensorPower Y n := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih =>
    change tensorPower (X*Y) n ⊗ₖ (X*Y) = (tensorPower X n ⊗ₖ X) * (tensorPower Y n ⊗ₖ Y)
    rw [← Matrix.mul_kronecker_mul, ih]

theorem tensorPower_star (X : Matrix d d ℂ) (n : ℕ) :
    tensorPower (star X) n = star (tensorPower X n) := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih =>
    change tensorPower (star X) n ⊗ₖ star X = (tensorPower X n ⊗ₖ X).conjTranspose
    rw [Matrix.conjTranspose_kronecker, ih]; rfl

omit [Fintype d] in
theorem tensorPower_one (n : ℕ) : tensorPower (1 : Matrix d d ℂ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorPower (1 : Matrix d d ℂ) n ⊗ₖ 1 = 1
    rw [ih, Matrix.one_kronecker_one]; rfl

theorem tensorPower_trace (X : Matrix d d ℂ) (n : ℕ) : (tensorPower X n).trace = X.trace ^ n := by
  induction n with
  | zero =>
    change (1 : Matrix PUnit PUnit ℂ).trace = _
    simp [Matrix.trace_one]
  | succ n ih =>
    change (tensorPower X n ⊗ₖ X).trace = _
    rw [Matrix.trace_kronecker, ih, pow_succ]

theorem tensorPower_nonneg {X : Matrix d d ℂ} (hX : 0 ≤ X) (n : ℕ) : 0 ≤ tensorPower X n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    exact ((Matrix.nonneg_iff_posSemidef.mp ih).kronecker (Matrix.nonneg_iff_posSemidef.mp hX)).nonneg

/-- Average tensor-power density for a law on one-site density matrices. -/
noncomputable def meanTensorDensity (ν : Measure (densityMatrices d)) (n : ℕ) :
    Matrix (Sites d n) (Sites d n) ℂ := ∫ T, tensorPower (T : Matrix d d ℂ) n ∂ν

theorem integrable_tensorDensity [Nonempty d] (ν : Measure (densityMatrices d)) [IsFiniteMeasure ν]
    (n : ℕ) : Integrable (fun T : densityMatrices d => tensorPower (T : Matrix d d ℂ) n) ν := by
  let : CompactSpace (densityMatrices d) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices d)
  exact ((continuous_tensorPower n).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem meanTensorDensity_mem [Nonempty d] (ν : Measure (densityMatrices d)) [IsProbabilityMeasure ν]
    (n : ℕ) : meanTensorDensity ν n ∈ densityMatrices (Sites d n) := by
  refine ⟨integral_nonneg (fun T => tensorPower_nonneg T.property.1 n), ?_⟩
  let tr := (Matrix.traceLinearMap (Sites d n) ℂ ℂ).restrictScalars ℝ |>.toContinuousLinearMap
  have h := tr.integral_comp_comm (integrable_tensorDensity ν n)
  change (∫ T : densityMatrices d, (tensorPower T.val n).trace ∂ν) = (meanTensorDensity ν n).trace at h
  rw [← h]
  simp [tensorPower_trace, trace_eq_one_of_mem_densityMatrices d]

/-- Unitary invariance of the one-site law implies that its mean tensor
density commutes with every tensor power of a unitary matrix. -/
theorem meanTensorDensity_commute_tensorPower [Nonempty d] (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] (n : ℕ) (u : unitary (Matrix d d ℂ))
    (hu : MeasurePreserving (conjDensity u) ν ν) :
    Commute (meanTensorDensity ν n) (tensorPower u.val n) := by
  let U := tensorPower u.val n
  let Φ := fun T : densityMatrices d => tensorPower T.val n
  have hΦ : Continuous Φ := (continuous_tensorPower n).comp continuous_subtype_val
  have he : (∫ T, Φ (conjDensity u T) ∂ν) = meanTensorDensity ν n := by
    calc
      _ = ∫ T, Φ T ∂(ν.map (conjDensity u)) :=
        (integral_map hu.measurable.aemeasurable hΦ.aestronglyMeasurable).symm
      _ = _ := by rw [hu.map_eq]; rfl
  have hex (T : densityMatrices d) : Φ (conjDensity u T) = U * Φ T * star U := by
    dsimp [Φ, conjDensity, U]
    rw [tensorPower_mul, tensorPower_mul, tensorPower_star]
  have hi := integrable_tensorDensity ν n
  have hi' : Integrable (fun T => U * Φ T) ν :=
    ((ContinuousLinearMap.mul ℝ _ U).integrable_comp (φ := Φ) hi)
  simp_rw [hex] at he
  rw [integral_mul_const_of_integrable hi', integral_const_mul_of_integrable hi] at he
  have hU : star U * U = 1 := by
    dsimp [U]
    rw [← tensorPower_star, ← tensorPower_mul, Unitary.star_mul_self_of_mem u.property, tensorPower_one]
  change U * meanTensorDensity ν n * star U = meanTensorDensity ν n at he
  change meanTensorDensity ν n * U = U * meanTensorDensity ν n
  calc
    _ = (U * meanTensorDensity ν n * star U) * U := by rw [he]
    _ = _ := by rw [mul_assoc, hU, mul_one]

attribute [local instance] LieRing.ofAssociativeRing

/-- Exponentiating the infinitesimal collective action gives the tensor
power of the one-site exponential. -/
theorem tensorPower_exp (X : Matrix d d ℂ) (n : ℕ) :
    tensorPower (NormedSpace.exp X) n = NormedSpace.exp (collectiveLie d n X) := by
  induction n with
  | zero => simp [tensorPower, collectiveLie]
  | succ n ih =>
    let : NormedAlgebra ℚ (Matrix (Sites d n × d) (Sites d n × d) ℂ) := .restrictScalars ℚ ℂ _
    let : NormedAlgebra ℚ (Matrix (Sites d n) (Sites d n) ℂ) := .restrictScalars ℚ ℂ _
    let : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℂ _
    let L := amplifyLeft (Sites d n) d
    let R := amplifyRight (Sites d n) d
    change tensorPower (NormedSpace.exp X) n ⊗ₖ NormedSpace.exp X =
      NormedSpace.exp (L (collectiveLie d n X) + R X)
    rw [NormedSpace.exp_add_of_commute (amplify_commute _ _)]
    rw [← NormedSpace.map_exp L L.toLinearMap.continuous_of_finiteDimensional, ← NormedSpace.map_exp R R.toLinearMap.continuous_of_finiteDimensional, ← ih]
    change tensorPower (NormedSpace.exp X) n ⊗ₖ NormedSpace.exp X =
      (tensorPower (NormedSpace.exp X) n ⊗ₖ 1) * (1 ⊗ₖ NormedSpace.exp X)
    rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]

/-- Differentiating unitary invariance gives exact commutation with
collective skew-adjoint generators. -/
theorem meanTensorDensity_commute_collective_of_skew [Nonempty d] (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (n : ℕ) (X : Matrix d d ℂ) (hX : star X = -X) :
    Commute (meanTensorDensity ν n) (collectiveLie d n X) := by
  let : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℂ _
  let W := meanTensorDensity ν n
  let Y := collectiveLie d n X
  have he (t : ℝ) : W * NormedSpace.exp (t • Y) = NormedSpace.exp (t • Y) * W := by
    have hu : NormedSpace.exp (t • X) ∈ unitary (Matrix d d ℂ) :=
      NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by simp [skewAdjoint.mem_iff, hX])
    have h := (meanTensorDensity_commute_tensorPower ν n ⟨_, hu⟩ (hν _)).eq
    rw [tensorPower_exp, ← Complex.coe_smul t X, map_smul, Complex.coe_smul] at h
    exact h
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const Y (0 : ℝ)
  exact (hd.const_mul W).unique (by simpa only [he] using hd.mul_const W)

/-- The averaged density commutes with the collective action of every complex
matrix, since the skew-adjoint matrices span the full complex matrix algebra. -/
theorem meanTensorDensity_commute_collective [Nonempty d] (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (n : ℕ) (X : Matrix d d ℂ) : Commute (meanTensorDensity ν n) (collectiveLie d n X) := by
  have ha (H : selfAdjoint (Matrix d d ℂ)) :
      Commute (meanTensorDensity ν n) (collectiveLie d n H.val) := by
    have h := meanTensorDensity_commute_collective_of_skew ν hν n (Complex.I • H.val)
      (H.property.smul_mem_skewAdjoint Complex.conj_I)
    rw [map_smul] at h
    simpa [smul_smul] using h.smul_right (-Complex.I)
  rw [← realPart_add_I_smul_imaginaryPart X, map_add, map_smul]
  exact (ha _).add_right ((ha _).smul_right Complex.I)

end Marcinkiewicz.FiniteCutoff
