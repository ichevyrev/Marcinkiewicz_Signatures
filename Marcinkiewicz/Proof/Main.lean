module

public import Marcinkiewicz.DegreeBound
public import Marcinkiewicz.QuadraticConclusion

public section

namespace Marcinkiewicz.Proof.Main

open MeasureTheory

attribute [local instance] LieRing.ofAssociativeRing

/-- The main theorem of *A Marcinkiewicz theorem for polynomial signature cumulants*. -/
theorem polynomial_signature_cumulant
    {V ι Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (_hX : Measurable X) (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    (∃ (r : ℕ) (H₀ : L) (H : Fin r → L),
      A = (H₀ : TensorAlgebra ℝ V) + (1 / 2 : ℝ) • ∑ j, (H j : TensorAlgebra ℝ V) ^ 2) ∧
    A ∈ (1 ⊔ L.toSubmodule) ^ 2 := by
  exact polynomial_signature_cumulant_of_mem_filtration_two b A X hg hi he
    (mem_filtration_two_of_expected_exp b A X hg hi he)

end Marcinkiewicz.Proof.Main
