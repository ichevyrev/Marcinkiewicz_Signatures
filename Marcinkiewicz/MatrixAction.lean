module

public import Marcinkiewicz.Coproduct
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-! # The matrix action on both sides

The map Z ↦ (T ↦ ZT + TZᴴ) is a real Lie representation on the complex
matrix space. Its extension on tensor generators agrees with this formula
on every Lie polynomial (Section 2, after `eq:action`).
-/

@[expose] public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Infinitesimal action of matrices by left multiplication and adjoint right multiplication. -/
noncomputable def matrixAction :
    Matrix d d ℂ →ₗ⁅ℝ⁆ Module.End ℂ (Matrix d d ℂ) where
  toFun Z := LinearMap.mulLeft ℂ Z + LinearMap.mulRight ℂ Z.conjTranspose
  map_add' X Y := by
    ext1 T
    change (X + Y) * T + T * (X + Y).conjTranspose = (X*T + T*X.conjTranspose) + (Y*T + T*Y.conjTranspose)
    rw [Matrix.conjTranspose_add, add_mul, mul_add]
    abel
  map_smul' c X := by
    ext1 T
    change (c • X) * T + T * (c • X).conjTranspose = c • (X * T + T * X.conjTranspose)
    simp [Matrix.conjTranspose_smul, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  map_lie' {X Y} := by
    ext1 T
    change (X*Y - Y*X) * T + T * (X*Y - Y*X).conjTranspose =
      X * (Y*T + T*Y.conjTranspose) + (Y*T + T*Y.conjTranspose)*X.conjTranspose -
      (Y * (X*T + T*X.conjTranspose) + (X*T + T*X.conjTranspose)*Y.conjTranspose)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    noncomm_ring

@[simp] theorem matrixAction_apply (Z T : Matrix d d ℂ) :
    matrixAction Z T = Z*T + T*Z.conjTranspose := rfl

/-- The superoperator of a word is the unshuffle sum over its two tensor factors. -/
theorem matrixAction_word {ι : Type*} (N : ι → Matrix d d ℂ) (w : List ι) (T : Matrix d d ℂ) :
    ((w.map fun i => matrixAction (N i)).prod) T =
      ((unshuffles w).map fun (u, v) => (u.map N).prod * T * (v.map N).prod.conjTranspose).sum := by
  induction w with
  | nil => simp [unshuffles]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, matrixAction_apply, ih,
      unshuffles, List.map_append, List.sum_append, List.map_map]
    induction unshuffles w with
    | nil => simp
    | cons uv l hl =>
      rcases uv with ⟨u,v⟩
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, Function.comp_apply,
        List.prod_cons, Matrix.conjTranspose_mul, mul_assoc] at hl ⊢
      conv_lhs => rw [add_add_add_comm, hl]
      conv_rhs => rw [add_add_add_comm]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The superoperator evaluation associated to a real-linear matrix evaluation. -/
noncomputable def tensorMatrixAction (N : V →ₗ[ℝ] Matrix d d ℂ) :
    TensorAlgebra ℝ V →ₐ[ℝ] Module.End ℂ (Matrix d d ℂ) :=
  TensorAlgebra.lift ℝ (matrixAction.toLinearMap.comp N)

theorem tensorMatrixAction_liePolynomial (N : V →ₗ[ℝ] Matrix d d ℂ)
    {H : TensorAlgebra ℝ V}
    (hH : H ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))) :
    tensorMatrixAction N H = matrixAction (TensorAlgebra.lift ℝ N H) := by
  induction hH using LieSubalgebra.lieSpan_induction with
  | mem _ hv =>
    obtain ⟨v, rfl⟩ := hv
    simp [tensorMatrixAction]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul a x _ hx => simp [hx]
  | lie x y _ _ hx hy =>
    change (tensorMatrixAction N).toLieHom ⁅x, y⁆ = matrixAction ((TensorAlgebra.lift ℝ N).toLieHom ⁅x, y⁆)
    simp only [LieHom.map_lie, AlgHom.toLieHom_apply]
    rw [hx, hy]

/-- On every real tensor polynomial the two-sided action commutes with the adjoint.
Consequently it restricts to the real subspace of Hermitian matrices. -/
theorem tensorMatrixAction_conjTranspose (N : V →ₗ[ℝ] Matrix d d ℂ)
    (A : TensorAlgebra ℝ V) (T : Matrix d d ℂ) :
    ((tensorMatrixAction N A) T).conjTranspose = (tensorMatrixAction N A) T.conjTranspose := by
  induction A using TensorAlgebra.induction generalizing T with
  | algebraMap a =>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul]
  | ι v =>
    simp [tensorMatrixAction, matrixAction_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, add_comm]
  | mul A B hA hB =>
    simp only [map_mul, Module.End.mul_apply, hA, hB]
  | add A B hA hB =>
    simp [hA, hB, Matrix.conjTranspose_add]

end Marcinkiewicz
