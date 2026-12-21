module

public import Marcinkiewicz.CutoffMeasurement
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.NoncommRing

/-! # Exact collective Lie representations on finite tensor powers

The sum of a generator's copies on tensor sites is an exact Lie representation.
The ordinary operator norm grows at most linearly in the number of copies.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- Acting only on the left tensor factor. -/
noncomputable def amplifyLeft (d e : Type*) [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] :
    Matrix d d ℂ →⋆ₐ[ℂ] Matrix (d × e) (d × e) ℂ where
  toFun x := x ⊗ₖ 1
  map_add' x y := Matrix.add_kronecker x y _
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_mul' x y := by
    simpa only [one_mul] using Matrix.mul_kronecker_mul x y (1 : Matrix e e ℂ) (1 : Matrix e e ℂ)
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  map_star' x := by
    change x.conjTranspose ⊗ₖ 1 = (x ⊗ₖ (1 : Matrix e e ℂ)).conjTranspose
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Acting only on the right tensor factor. -/
noncomputable def amplifyRight (d e : Type*) [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] :
    Matrix e e ℂ →⋆ₐ[ℂ] Matrix (d × e) (d × e) ℂ where
  toFun x := 1 ⊗ₖ x
  map_add' x y := Matrix.kronecker_add _ x y
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.kronecker_zero _
  map_mul' x y := by
    simpa only [one_mul] using Matrix.mul_kronecker_mul (1 : Matrix d d ℂ) (1 : Matrix d d ℂ) x y
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  map_star' x := by
    change 1 ⊗ₖ x.conjTranspose = ((1 : Matrix d d ℂ) ⊗ₖ x).conjTranspose
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem amplify_commute (x : Matrix d d ℂ) (y : Matrix e e ℂ) :
    Commute (amplifyLeft d e x) (amplifyRight d e y) := by
  change (x ⊗ₖ 1) * (1 ⊗ₖ y) = (1 ⊗ₖ y) * (x ⊗ₖ 1)
  simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]

/-- The diagonal Lie representation on a tensor product of two matrix representations. -/
noncomputable def tensorSumLie : (Matrix d d ℂ × Matrix e e ℂ) →ₗ⁅ℂ⁆ Matrix (d × e) (d × e) ℂ where
  toLinearMap := (amplifyLeft d e).toLinearMap.comp (LinearMap.fst ℂ _ _) +
    (amplifyRight d e).toLinearMap.comp (LinearMap.snd ℂ _ _)
  map_lie' {x y} := by
    change amplifyLeft d e (x.1*y.1-y.1*x.1) + amplifyRight d e (x.2*y.2-y.2*x.2) =
      (amplifyLeft d e x.1 + amplifyRight d e x.2) * (amplifyLeft d e y.1 + amplifyRight d e y.2) -
      (amplifyLeft d e y.1 + amplifyRight d e y.2) * (amplifyLeft d e x.1 + amplifyRight d e x.2)
    simp only [map_sub, map_mul, add_mul, mul_add, (amplify_commute x.1 y.2).eq,
      (amplify_commute y.1 x.2).eq]
    abel

/-- Collective generators, before dividing by the number of tensor factors. -/
noncomputable def collectiveLie (d : Type*) [Fintype d] [DecidableEq d] :
    (n : ℕ) → Matrix d d ℂ →ₗ⁅ℂ⁆ Matrix (Sites d n) (Sites d n) ℂ
  | 0 => 0
  | n+1 => tensorSumLie.comp ((collectiveLie d n).prod LieHom.id)

theorem collectiveLie_succ (x : Matrix d d ℂ) (n : ℕ) :
    collectiveLie d (n+1) x = amplifyLeft (Sites d n) d (collectiveLie d n x) +
      amplifyRight (Sites d n) d x := rfl

theorem norm_collectiveLie_le (x : Matrix d d ℂ) (n : ℕ) : ‖collectiveLie d n x‖ ≤ n * ‖x‖ := by
  induction n with
  | zero => simp [collectiveLie]
  | succ n ih =>
    rw [collectiveLie_succ, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((NonUnitalStarAlgHom.norm_apply_le _ _).trans ih) (NonUnitalStarAlgHom.norm_apply_le _ _))

theorem collectiveLie_star (x : Matrix d d ℂ) (n : ℕ) :
    collectiveLie d n (star x) = star (collectiveLie d n x) := by
  induction n with
  | zero => simp [collectiveLie]
  | succ n ih =>
    rw [collectiveLie_succ, collectiveLie_succ, ih, map_star, map_star]
    exact (star_add _ _).symm

/-- Finite tensor powers of a rectangular matrix, in particular of an isometric inclusion. -/
noncomputable def tensorEmbedding (v : Matrix e d ℂ) : (n : ℕ) → Matrix (Sites e n) (Sites d n) ℂ
  | 0 => fun _ _ => 1
  | n+1 => tensorEmbedding v n ⊗ₖ v

private theorem unit_matrix_isometry {α β : Type*} [Unique α] [Unique β] [Fintype α] [DecidableEq β] :
    let v : Matrix α β ℂ := fun _ _ => 1
    v.conjTranspose * v = 1 := by
  ext i j
  change (∑ _ : α, star (1 : ℂ) * 1) = (1 : Matrix β β ℂ) i j
  simp [Matrix.one_apply, Subsingleton.elim i j]

private theorem kronecker_isometry {i j k l : Type*} [Fintype i] [Fintype k] [DecidableEq j] [DecidableEq l]
    {u : Matrix i j ℂ} {v : Matrix k l ℂ} (hu : u.conjTranspose * u = 1)
    (hv : v.conjTranspose * v = 1) : (u ⊗ₖ v).conjTranspose * (u ⊗ₖ v) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu, hv, Matrix.one_kronecker_one]

omit [Fintype d] [DecidableEq e] in
theorem tensorEmbedding_isometry (v : Matrix e d ℂ) (hv : v.conjTranspose * v = 1) (n : ℕ) :
    (tensorEmbedding v n).conjTranspose * tensorEmbedding v n = 1 := by
  induction n with
  | zero =>
    let : Unique (Sites e 0) := inferInstanceAs (Unique PUnit)
    let : Unique (Sites d 0) := inferInstanceAs (Unique PUnit)
    exact unit_matrix_isometry
  | succ n ih => exact kronecker_isometry ih hv

/-- The derivative of the tensor power of `v` in the direction `D`. -/
noncomputable def tensorTangent (v D : Matrix e d ℂ) : (n : ℕ) → Matrix (Sites e n) (Sites d n) ℂ
  | 0 => 0
  | n+1 => tensorTangent v D n ⊗ₖ v + tensorEmbedding v n ⊗ₖ D

private theorem tangent_orthogonal_step {i j k l : Type*} [Fintype i] [Fintype k]
    {u A : Matrix i j ℂ} {v B : Matrix k l ℂ} (hA : u.conjTranspose * A = 0)
    (hB : v.conjTranspose * B = 0) :
    (u ⊗ₖ v).conjTranspose * (A ⊗ₖ v + u ⊗ₖ B) = 0 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    hA, hB, Matrix.kronecker_zero, Matrix.zero_kronecker, add_zero]

omit [Fintype d] [DecidableEq d] [DecidableEq e] in
theorem tensorTangent_orthogonal (v D : Matrix e d ℂ) (hD : v.conjTranspose * D = 0) (n : ℕ) :
    (tensorEmbedding v n).conjTranspose * tensorTangent v D n = 0 := by
  induction n with
  | zero => simp [tensorTangent]
  | succ n ih => exact tangent_orthogonal_step ih hD

private theorem tangent_square_step {i j k l : Type*} [Fintype i] [Fintype k] [DecidableEq j] [DecidableEq l]
    {u A : Matrix i j ℂ} {v B : Matrix k l ℂ} (hu : u.conjTranspose * u = 1)
    (hv : v.conjTranspose * v = 1) (hB : v.conjTranspose * B = 0) :
    (A ⊗ₖ v + u ⊗ₖ B).conjTranspose * (A ⊗ₖ v + u ⊗ₖ B) =
      (A.conjTranspose * A) ⊗ₖ 1 + 1 ⊗ₖ (B.conjTranspose * B) := by
  have hBv : B.conjTranspose * v = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hB
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, hu, hv, hB, hBv, Matrix.kronecker_zero, add_zero, zero_add]

omit [DecidableEq e] in
/-- Cross terms of the squared collective measurement error vanish on different sites. -/
theorem tensorTangent_square (v D : Matrix e d ℂ) (hv : v.conjTranspose * v = 1)
    (hD : v.conjTranspose * D = 0) (n : ℕ) :
    (tensorTangent v D n).conjTranspose * tensorTangent v D n = collectiveLie d n (D.conjTranspose * D) := by
  induction n with
  | zero => simp [tensorTangent, collectiveLie]
  | succ n ih =>
    have he := tangent_square_step (A := tensorTangent v D n) (tensorEmbedding_isometry v hv n) hv hD
    rw [ih] at he
    exact he

omit [DecidableEq e] in
/-- The unnormalized error grows like the square root of the number of factors. -/
theorem norm_tensorTangent_sq_le (v D : Matrix e d ℂ) (hv : v.conjTranspose * v = 1)
    (hD : v.conjTranspose * D = 0) (n : ℕ) :
    ‖tensorTangent v D n‖ ^ 2 ≤ n * ‖D‖ ^ 2 := by
  simpa only [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, tensorTangent_square v D hv hD]
    using norm_collectiveLie_le (D.conjTranspose * D) n

end Marcinkiewicz.FiniteCutoff
