module

public import Mathlib.Algebra.Algebra.Operations

/-! # The filtration bound for a sum of squares

For a submodule `L` of an associative algebra, `(1 ⊔ L) ^ 2` is the span
of products of at most two elements of `L`. Taking `L` to be the Lie
polynomials gives the second step of the PBW filtration.
-/

public section

namespace Marcinkiewicz

theorem add_smul_sum_sq_mem_filtration_two
    {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (L : Submodule R A) {r : ℕ} (H₀ : L) (H : Fin r → L) (c : R) :
    (H₀ : A) + c • ∑ j, (H j : A) ^ 2 ∈ (1 ⊔ L) ^ 2 := by
  let F : Submodule R A := 1 ⊔ L
  have hL : L ≤ F := le_sup_right
  have hOne : (1 : A) ∈ F := Submodule.one_le.mp le_sup_left
  rw [pow_two]
  apply Submodule.add_mem
  · simpa only [one_mul] using Submodule.mul_mem_mul hOne (hL H₀.property)
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    simpa only [pow_two] using Submodule.mul_mem_mul (hL (H j).property) (hL (H j).property)

end Marcinkiewicz
