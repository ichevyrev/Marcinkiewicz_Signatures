module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Weighted square roots of even coefficients

In the second-moment estimate in Lemma 2, taking a
square root and passing to even degrees preserves convergence at every radius.
-/

public section

namespace Marcinkiewicz

theorem summable_sqrt_even_of_summable_weights {m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n)
    (h : ∀ R : ℝ, 0 < R → Summable (fun n => R ^ n * m n)) {r : ℝ} (hr : 0 < r) :
    Summable (fun j : ℕ => r ^ j * Real.sqrt (m (2 * j))) := by
  let R := 2 * r
  have hR : 0 < R := mul_pos (by norm_num : (0 : ℝ) < 2) hr
  let S := ∑' n : ℕ, R ^ n * m n
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hr.le _) (Real.sqrt_nonneg _))
    (f := fun j : ℕ => (1 / 2 : ℝ) ^ j * Real.sqrt S) ?_
    (summable_geometric_two.mul_right _)
  intro j
  have hb : R ^ (2 * j) * m (2 * j) ≤ S :=
    (h R hR).le_tsum (2 * j) (fun n _ => mul_nonneg (pow_nonneg hR.le n) (hm n))
  have hs : R ^ j * Real.sqrt (m (2 * j)) ≤ Real.sqrt S := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (hm _), ← pow_mul, Nat.mul_comm j 2]
    exact hb
  calc
    r ^ j * Real.sqrt (m (2 * j)) =
        (1 / 2 : ℝ) ^ j * (R ^ j * Real.sqrt (m (2 * j))) := by
      rw [← mul_assoc, ← mul_pow]
      congr 2
      dsimp [R]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num) _)

end Marcinkiewicz
