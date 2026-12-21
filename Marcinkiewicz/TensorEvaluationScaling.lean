module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.Basic.Real.Basic

/-! # Evaluation of homogeneous tensors and Lie polynomials -/

public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

variable {V B C K : Type*} [AddCommGroup V] [Module ℝ V]
    [CommRing K] [Algebra ℝ K] [Ring B] [Algebra ℝ B] [Algebra K B] [IsScalarTower ℝ K B]
    [Ring C] [Algebra ℝ C] [Algebra K C] [IsScalarTower ℝ K C]

/-- Every Lie polynomial commutes with composition of the generator evaluation
and a Lie homomorphism, even when that homomorphism is not multiplicative. -/
theorem lift_comp_lieHom_of_mem_lieSpan (N : V →ₗ[ℝ] B) (F : B →ₗ⁅K⁆ C)
    {H : TensorAlgebra ℝ V} (hH : H ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))) :
    TensorAlgebra.lift ℝ ((F.toLinearMap.restrictScalars ℝ).comp N) H =
      F (TensorAlgebra.lift ℝ N H) := by
  let G := F.toLinearMap.restrictScalars ℝ
  induction hH using LieSubalgebra.lieSpan_induction with
  | mem _ hv => obtain ⟨v, rfl⟩ := hv; simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx =>
    change TensorAlgebra.lift ℝ _ (a • x) = G (TensorAlgebra.lift ℝ N (a • x))
    rw [map_smul, map_smul, map_smul, hx]
    rfl
  | lie x y _ _ hx hy =>
    change (TensorAlgebra.lift ℝ _).toLieHom ⁅x, y⁆ = F ((TensorAlgebra.lift ℝ N).toLieHom ⁅x, y⁆)
    simp only [LieHom.map_lie, AlgHom.toLieHom_apply, hx, hy]

/-- On the degree-h tensor layer, multiplying every generator by a scalar c
multiplies the evaluation by c^h. -/
theorem lift_smul_of_mem_generator_pow (N : V →ₗ[ℝ] B) (c : K)
    {h : ℕ} {H : TensorAlgebra ℝ V}
    (hH : H ∈ (LinearMap.range (TensorAlgebra.ι ℝ : V →ₗ[ℝ] TensorAlgebra ℝ V)) ^ h) :
    TensorAlgebra.lift ℝ (c • N) H = c ^ h • TensorAlgebra.lift ℝ N H := by
  induction hH using Submodule.pow_induction_on_left' with
  | algebraMap a => simp
  | add x y i hx hy ihx ihy => simp [ihx, ihy, smul_add]
  | mem_mul x hx i y hy ih =>
    obtain ⟨v, rfl⟩ := hx
    simp only [map_mul, TensorAlgebra.lift_ι_apply, LinearMap.smul_apply, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

end Marcinkiewicz
