module

public import Mathlib.Analysis.Matrix.Order

/-! # Positive quadratic coefficients in an associative algebra

The real matrix of a nonnegative quadratic symbol admits a Gram
factorisation. Taking the same real combinations of its Lie factors gives
the associative squares in the proof of Theorem 1 in Section 9.
-/

public section

open scoped MatrixOrder

namespace Marcinkiewicz

theorem exists_half_sum_sq_of_posSemidef {A ι : Type*} [Ring A] [Algebra ℝ A]
    [Fintype ι] (L : Submodule ℝ A) (X : ι → L) (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef) :
    ∃ H : ι → L, ∑ i, ∑ j, Q i j • ((X i : A) * (X j : A)) =
      (1 / 2 : ℝ) • ∑ k, (H k : A) ^ 2 := by
  classical
  let B := CFC.sqrt Q
  have hB : B.conjTranspose * B = Q := by
    have hsym : B.conjTranspose = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
    rw [hsym, ← sq, CFC.sq_sqrt Q hQ.nonneg]
  let Y (k : ι) : L := ∑ i, B k i • X i
  have gram : ∑ i, ∑ j, Q i j • ((X i : A) * (X j : A)) = ∑ k, (Y k : A) ^ 2 := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [← hB]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_smul,
      Y, Submodule.coe_sum, Submodule.coe_smul_of_tower, sq, Fintype.sum_mul_sum,
      smul_mul_smul_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  refine ⟨fun k => Real.sqrt 2 • Y k, gram.trans ?_⟩
  simp only [Submodule.coe_smul_of_tower, smul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.smul_sum, smul_smul]
  norm_num

end Marcinkiewicz
