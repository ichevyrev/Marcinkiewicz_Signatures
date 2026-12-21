module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Marcinkiewicz.Grouplike
import Marcinkiewicz.Proof.Main

public section

namespace Marcinkiewicz

open MeasureTheory

attribute [local instance] LieRing.ofAssociativeRing

/-- The main theorem of *A Marcinkiewicz theorem for polynomial signature cumulants*. -/
theorem polynomial_signature_cumulant
    {V ι Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hX : Measurable X) (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    (∃ (r : ℕ) (H₀ : L) (H : Fin r → L),
      A = (H₀ : TensorAlgebra ℝ V) + (1 / 2 : ℝ) • ∑ j, (H j : TensorAlgebra ℝ V) ^ 2) ∧
    A ∈ (1 ⊔ L.toSubmodule) ^ 2 := by
  exact Marcinkiewicz.Proof.Main.polynomial_signature_cumulant b μ A X hX hg hi he

end Marcinkiewicz
