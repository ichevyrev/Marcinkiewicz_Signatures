module

public import Marcinkiewicz.Main

/-! # The Marcinkiewicz conjecture for polynomial signature cumulants -/

public section

namespace Marcinkiewicz

open MeasureTheory

attribute [local instance] LieRing.ofAssociativeRing

/-- The conclusion of Conjecture 1 in the introduction. The half-sum of
Lie squares belongs to LL, so no scalar summand is needed in L + LL. -/
theorem polynomial_signature_cumulant_mem_lie_add_lie_mul
    {V ι Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hX : Measurable X) (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    A ∈ L.toSubmodule ⊔ L.toSubmodule * L.toSubmodule := by
  intro L
  obtain ⟨r, h, f, hA⟩ := (polynomial_signature_cumulant b μ A X hX hg hi he).1
  rw [hA]
  refine Submodule.mem_sup.mpr ⟨_, h.property, _, ?_, rfl⟩
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ => ?_))
  rw [pow_two]
  exact Submodule.mul_mem_mul (f j).property (f j).property

end Marcinkiewicz
