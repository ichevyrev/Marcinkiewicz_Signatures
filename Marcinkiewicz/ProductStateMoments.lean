module

public import Marcinkiewicz.CutoffTraceModel
public import Marcinkiewicz.CollectiveComparison
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Support

/-! # Ordered moments of collective observables in product states -/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Marcinkiewicz.FiniteCutoff

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] LieRing.ofAssociativeRing

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The positive linear functional defined by a positive density. -/
noncomputable def traceState (T : Matrix d d ℂ) (hT : 0 ≤ T) : Matrix d d ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((Matrix.traceLinearMap d ℂ ℂ).comp ((LinearMap.mul ℂ _).flip T)) (by
    intro P hP
    change 0 ≤ (P*T).trace
    obtain ⟨U, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact ((Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same U).trace_nonneg)

theorem traceState_apply (T X : Matrix d d ℂ) (hT : 0 ≤ T) : traceState T hT X = (X*T).trace := rfl

/-- Expectation in the tensor product of n copies of a one-site state. -/
noncomputable def productState (T : densityMatrices d) (n : ℕ) :
    Matrix (Sites d n) (Sites d n) ℂ →ₚ[ℂ] ℂ :=
  traceState (tensorPower T.val n) (tensorPower_nonneg T.property.1 n)

theorem productState_one (T : densityMatrices d) (n : ℕ) : productState T n 1 = 1 := by
  change (_ * tensorPower T.val n).trace = _
  rw [one_mul, tensorPower_trace, trace_eq_one_of_mem_densityMatrices d T.property, one_pow]

theorem productState_kronecker (T : densityMatrices d) (n : ℕ)
    (X : Matrix (Sites d n) (Sites d n) ℂ) (Y : Matrix d d ℂ) :
    productState T (n+1) (X ⊗ₖ Y) = productState T n X * (Y*T.val).trace := by
  change ((X ⊗ₖ Y)*(tensorPower T.val n ⊗ₖ T.val)).trace = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]; rfl

theorem productState_collective (T : densityMatrices d) (n : ℕ) (H : Matrix d d ℂ) :
    productState T n (collectiveLie d n H) = n * (H*T.val).trace := by
  induction n with
  | zero => simp [collectiveLie]
  | succ n ih =>
    change (((collectiveLie d n H ⊗ₖ (1 : Matrix d d ℂ)) +
      (1 : Matrix (Sites d n) (Sites d n) ℂ) ⊗ₖ H) *
      (tensorPower T.val n ⊗ₖ T.val)).trace = _
    change (collectiveLie d n H * tensorPower T.val n).trace = _ at ih
    simp only [← Matrix.mul_kronecker_mul, Matrix.trace_add, Matrix.trace_kronecker,
      one_mul, ih, tensorPower_trace, trace_eq_one_of_mem_densityMatrices d T.property, one_pow,
      mul_one, Nat.cast_succ, add_mul]

theorem productState_collective_variance (T : densityMatrices d) (H : Matrix d d ℂ)
    (hH : (H*T.val).trace = 0) (n : ℕ) :
    productState T n (collectiveLie d n H * star (collectiveLie d n H)) =
      n * (H*star H*T.val).trace := by
  induction n with
  | zero => simp [collectiveLie]
  | succ n ih =>
    let K := collectiveLie d n H
    let P := tensorPower T.val n
    have hK : (K*P).trace = 0 := by
      change productState T n (collectiveLie d n H) = 0
      rw [productState_collective, hH, mul_zero]
    have hP : P.trace = 1 := by dsimp [P]; rw [tensorPower_trace, trace_eq_one_of_mem_densityMatrices d T.property, one_pow]
    change (K*K.conjTranspose*P).trace = _ at ih
    let Z := K ⊗ₖ (1 : Matrix d d ℂ) + (1 : Matrix (Sites d n) (Sites d n) ℂ) ⊗ₖ H
    change (Z * Z.conjTranspose * (P ⊗ₖ T.val)).trace = _
    simp only [Z, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      Matrix.trace_add, Matrix.trace_kronecker, hP, hK, hH, ih,
      trace_eq_one_of_mem_densityMatrices d T.property, mul_zero, zero_mul, mul_one, one_mul,
      zero_add, add_zero, Nat.cast_succ, add_mul]
    rfl

private theorem collectiveLie_one (n : ℕ) :
    collectiveLie d n (1 : Matrix d d ℂ) = (n : ℂ) • 1 := by
  induction n with
  | zero => simp [collectiveLie]
  | succ n ih =>
    rw [collectiveLie_succ, ih, map_smul, map_one, map_one, Nat.cast_succ, add_smul, one_smul]
    rfl

private theorem collectiveMean_sub_scalar (H : Matrix d d ℂ) (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    collectiveMean (H - c • 1) n = collectiveMean H n - c • 1 := by
  simp only [collectiveMean, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    map_sub, map_smul, collectiveLie_one, smul_sub, smul_smul]
  congr 2
  field_simp

private theorem productState_centered_variance_tendsto (T : densityMatrices d) (D : Matrix d d ℂ)
    (hD : (D*T.val).trace = 0) :
    Tendsto (fun n => ‖productState T n (collectiveMean D n * star (collectiveMean D n))‖)
      atTop (𝓝 0) := by
  have he (n : ℕ) : productState T n (collectiveMean D n * star (collectiveMean D n)) =
      (n : ℂ)⁻¹ * (D*star D*T.val).trace := by
    simp only [collectiveMean, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      star_smul, star_inv₀, star_natCast, smul_mul_assoc, Algebra.mul_smul_comm, map_smul,
      productState_collective_variance T D hD, smul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  simpa only [he, norm_mul, norm_inv, Complex.norm_natCast, zero_mul, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
      ‖(D*star D*T.val).trace‖

/-- All ordered words of collective means converge in the product state.
The proof removes one factor at a time by the positive-functional
Cauchy–Schwarz inequality and the one-site variance divided by n. -/
theorem tendsto_productState_word (T : densityMatrices d) (w : List (Matrix d d ℂ)) :
    Tendsto (fun n => productState T n ((w.map fun H => collectiveMean H n).prod))
      atTop (𝓝 ((w.map fun H => (H*T.val).trace).prod)) := by
  induction w with
  | nil => simp [productState_one]
  | cons H w ih =>
    let c := (H*T.val).trace
    let D := H - c • (1 : Matrix d d ℂ)
    let B (n : ℕ) := (w.map fun H => collectiveMean H n).prod
    let K := (w.map norm).prod
    have hD : (D*T.val).trace = 0 := by
      simp only [D, Matrix.sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
        trace_eq_one_of_mem_densityMatrices d T.property, smul_eq_mul, mul_one, c, sub_self]
    have he (n : ℕ) : Real.sqrt ‖productState T n (star (B n)*B n)‖ ≤ K := by
      have hh := (productState T n).norm_apply_le_of_nonneg _ (star_mul_self_nonneg (B n))
      rw [productState_one, norm_one, one_mul, CStarRing.norm_star_mul_self] at hh
      apply (Real.sqrt_le_sqrt hh).trans
      simpa only [← sq, Real.sqrt_sq (norm_nonneg _)] using norm_collectiveMean_word_le w n
    have h0 : Tendsto (fun n => productState T n (collectiveMean D n * B n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _)
        (g := fun n => Real.sqrt ‖productState T n (collectiveMean D n * star (collectiveMean D n))‖ * K)
      · intro n
        have hcs := PositiveLinearMap.norm_map_mul_star_le (productState T n)
          (collectiveMean D n) (star (B n))
        rw [star_star] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left (he n) (Real.sqrt_nonneg _))
      · simpa only [Real.sqrt_zero, zero_mul] using
          ((productState_centered_variance_tendsto T D hD).sqrt.mul_const K)
    have hlim := h0.add (ih.const_mul c)
    simp only [zero_add] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [D, collectiveMean_sub_scalar H c hn, Matrix.sub_mul, smul_mul_assoc,
      one_mul, map_sub, map_smul, smul_eq_mul, sub_add_cancel, List.map_cons, List.prod_cons, B]

/-- Integrating one-site product-state expectations gives the trace against
the mean tensor density, for each finite matrix. -/
theorem integral_productState [Nonempty d] (ν : Measure (densityMatrices d)) [IsFiniteMeasure ν]
    (n : ℕ) (Z : Matrix (Sites d n) (Sites d n) ℂ) :
    (∫ T, productState T n Z ∂ν) = (Z * meanTensorDensity ν n).trace := by
  let L := ((Matrix.traceLinearMap (Sites d n) ℂ ℂ).comp (Algebra.lmul ℂ _ Z)).restrictScalars ℝ
  exact L.toContinuousLinearMap.integral_comp_comm (integrable_tensorDensity ν n)

/-- Normalized ordered-word moments of the intensive generators converge
to the classical one-site joint moments against any law on density matrices. -/
theorem tendsto_meanTensorDensity_word [Nonempty d] (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] {ι : Type*} (H : ι → Matrix d d ℂ) (w : List ι) :
    Tendsto (fun n => (((w.map fun i => collectiveMean (H i) n).prod) * meanTensorDensity ν n).trace)
      atTop (𝓝 (∫ T : densityMatrices d, (w.map fun i => (H i * T.val).trace).prod ∂ν)) := by
  let Z (n : ℕ) := (w.map fun i => collectiveMean (H i) n).prod
  have hw (n : ℕ) : ‖Z n‖ ≤ ((w.map H).map norm).prod := by
    simpa only [Z, List.map_map, Function.comp_def] using norm_collectiveMean_word_le (w.map H) n
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n (T : densityMatrices d) => productState T n (Z n))
    (f := fun T => (w.map fun i => (H i*T.val).trace).prod)
    (fun _ => ((w.map H).map norm).prod) (fun n => ?_) (integrable_const _) (fun n => ?_)
    (ae_of_all _ fun T => by simpa only [Z, List.map_map, Function.comp_def] using tendsto_productState_word T (w.map H))
  · simpa only [integral_productState, Z, List.map_map, Function.comp_def] using h
  · have hc : Continuous (fun T : densityMatrices d => (Z n * tensorPower T.val n).trace) :=
      (continuous_const.mul ((continuous_tensorPower n).comp continuous_subtype_val)).matrix_trace
    exact hc.aestronglyMeasurable
  · apply ae_of_all
    intro T
    have hcs := PositiveLinearMap.norm_map_star_mul_le (productState T n) 1 (Z n)
    simp only [star_one, one_mul, productState_one, norm_one, Real.sqrt_one] at hcs
    have hh := (productState T n).norm_apply_le_of_nonneg _ (star_mul_self_nonneg (Z n))
    rw [productState_one, norm_one, one_mul, CStarRing.norm_star_mul_self] at hh
    exact hcs.trans ((Real.sqrt_le_sqrt hh).trans (by simpa only [← sq, Real.sqrt_sq (norm_nonneg _)] using hw n))

/-- The joint expectations of any finite observable tuple have precisely
the full image of the density matrices as the support of their law. -/
theorem support_stateCoords [Nonempty d] {ι : Type*} [Fintype ι]
    (H : ι → Matrix d d ℂ) (ν : Measure (densityMatrices d)) [ν.IsOpenPosMeasure] :
    (ν.map (fun T => stateCoords H T.val)).support = stateCoords H '' densityMatrices d := by
  let f (T : densityMatrices d) := stateCoords H T.val
  have hc : Continuous f := (continuous_stateCoords H).comp continuous_subtype_val
  have hclosed : IsClosed (stateCoords H '' densityMatrices d) :=
    ((isCompact_densityMatrices d).image (continuous_stateCoords H)).isClosed
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed hclosed
    exact (ae_map_iff hc.measurable.aemeasurable hclosed.measurableSet).mpr
      (ae_of_all _ fun T => ⟨T.val, T.property, rfl⟩)
  · rintro _ ⟨T, hT, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hU hOp
    rw [Measure.map_apply hc.measurable hOp.measurableSet]
    exact (hOp.preimage hc).measure_pos ν ⟨⟨T, hT⟩, hU⟩

end Marcinkiewicz.FiniteCutoff
