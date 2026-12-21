module

public import Marcinkiewicz.AngularComparison
public import Marcinkiewicz.FiltrationObstruction

/-! # The PBW degree bound for a polynomial signature cumulant -/

public section

namespace Marcinkiewicz

open Filter Set Topology Matrix MvPolynomial MeasureTheory FiniteCutoff
attribute [local instance] LieRing.ofAssociativeRing

/-- Under the full expected-exponential hypothesis, the cumulant is in the
second filtered piece of the enveloping algebra of the free Lie algebra. -/
theorem mem_filtration_two_of_expected_exp
    {V ι Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) :
    A ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (range (TensorAlgebra.ι ℝ))).toSubmodule)^2 := by
  classical
  by_contra hF
  obtain ⟨m, k, H, w, p, hm, _, hw, hp, hrest, d, fd, dd, nd, N, hN, _, hfail⟩ :=
    exists_failure_of_principal_symbol_of_not_mem_two A hF
  apply hfail
  intro θ x hx
  obtain ⟨z, _, y, hy, hz, _, h⟩ := angular_comparison b A X hg hi he N hN H w
    (fun i => (hw i).2) p (by omega : 0 < m) hp hrest θ
  refine ⟨y, hy, ?_⟩
  have bound := (mul_le_mul_of_nonneg_left (hz hx) (by norm_num : (0 : ℝ) ≤ 2)).trans h
  simpa only [re_phase_eq_symbolPhase, mul_assoc] using bound

end Marcinkiewicz
