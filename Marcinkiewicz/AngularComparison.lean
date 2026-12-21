module

public import Marcinkiewicz.PrincipalSymbolApproximation
public import Marcinkiewicz.CollectiveComparisonLimit

/-! # Angular comparison for arbitrary skew-Hermitian evaluations -/

public section

namespace Marcinkiewicz.FiniteCutoff

open MeasureTheory MvPolynomial Set
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing

/-- Proposition 12. Both extrema are attained on the joint expectation
body of the given evaluation. No approximation limits are assumed. -/
theorem angular_comparison
    {V ι Ω κ d : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ))
    [Fintype κ] [Fintype d] [DecidableEq d] [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ) (hN : ∀ v, star (N v) = -N v)
    (H : κ → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))
    (w : κ → ℕ) (hw : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i)
    (p : MvPolynomial κ ℝ) {m : ℕ} (hm : 0 < m) (hp : p.IsHomogeneous m)
    (hrest : A - symmetrisationMap H p ∈
      (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (range (TensorAlgebra.ι ℝ))).toSubmodule)^(m-1))
    (θ : ℝ) :
    let D := p.weightedTotalDegree w
    let q := weightedHomogeneousComponent w D p
    let K := stateCoords (fun j => observable (TensorAlgebra.lift ℝ N (H j))) '' densityMatrices d
    let α := Complex.I^m * Complex.exp (θ * Complex.I)^D
    let f := fun x => α.re * eval x q
    let g := fun y : κ → ℝ => eval (fun i => -2 * Real.sin (w i * θ) * y i) q
    ∃ x ∈ K, ∃ y ∈ K, IsMaxOn f K x ∧ IsMaxOn g K y ∧ 2 * f x ≤ g y := by
  intro D q K α f g
  let F := TensorAlgebra.lift ℝ N
  have hs (i : κ) := star_lift_lie_of_skew N hN (H i).property
  let Y := fun i => observable (F (H i))
  have hh (i : κ) : (Y i).IsHermitian := observable_isHermitian (hs i)
  let u := Complex.exp (θ * Complex.I)
  obtain ⟨t, R, ht, _, hn, hl, hr⟩ :=
    tendsto_normalized_collective_errors N H w hw hs p hm hp A hrest u
      (Complex.norm_exp_ofReal_mul_I θ)
  have comparison := symbol_at_angle_of_collective_approximations b A X hg hi he N Y hh q w m D θ t ht
    (fun j => symbolNormalization (t j) (R j) m D) (fun j => (hn j).le)
    (fun j => (R j : ℂ)*u) hl hr
  have hK : IsCompact K := (isCompact_densityMatrices d).image (continuous_stateCoords Y)
  obtain ⟨T, ht, _⟩ := exists_density_of_eigenvalue
    (Matrix.isHermitian_zero (n := d) (α := ℂ)) (Classical.arbitrary d)
  have hne : K.Nonempty := ⟨_, T, ht, rfl⟩
  have hf : Continuous f := continuous_const.mul q.continuous_eval
  have hg' : Continuous g := q.continuous_eval.comp
    (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  obtain ⟨x, hx, hmx⟩ := hK.exists_isMaxOn hne hf.continuousOn
  obtain ⟨y, hy, hmy⟩ := hK.exists_isMaxOn hne hg'.continuousOn
  obtain ⟨z, hz, hz'⟩ := comparison x hx
  refine ⟨x, hx, y, hy, hmx, hmy, ?_⟩
  apply le_trans _ (show g z ≤ g y from hmy hz)
  simpa only [f, g, α, re_phase_eq_symbolPhase, mul_assoc] using hz'

end Marcinkiewicz.FiniteCutoff
