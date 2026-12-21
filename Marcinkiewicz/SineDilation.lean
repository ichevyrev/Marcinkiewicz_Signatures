module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The sine dilation for the even-degree obstruction

At angle π/D the multiplier in degree h is bounded by an exponential in h.
The tangent line for sine, followed by 1+x ≤ exp(x), supplies the majorant
with equality at h = D/m (Section 8, degrees congruent to two modulo four).
-/

public section

namespace Marcinkiewicz

open Real Set

private theorem sin_le_tangent_exp {x a : ℝ} (hx : x ∈ Icc 0 π)
    (ha : a ∈ Ioo 0 π) :
    sin x ≤ sin a * exp ((cos a / sin a) * (x-a)) := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have ha' : a ∈ Icc 0 π := ⟨ha.1.le, ha.2.le⟩
  have ht : sin x ≤ sin a + cos a * (x-a) := by
    rcases lt_trichotomy a x with h | rfl | h
    · have h' := ConcaveOn.slope_le_of_hasDerivAt hc ha' hx h (hasDerivAt_sin a)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h'
      linarith
    · simp
    · have h' := ConcaveOn.le_slope_of_hasDerivAt hc hx ha' h (hasDerivAt_sin a)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h'
      linarith
  have hsin := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  calc
    _ ≤ sin a + cos a * (x-a) := ht
    _ = sin a * (((cos a / sin a) * (x-a)) + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hsin.le

/-- The diagonal sine multipliers admit a simultaneous geometric majorant
whose bihomogeneous scaling factor is exactly (2 sin(π/m))^m. -/
theorem exists_sine_degree_majorant {m D : ℕ} (hm : 1 < m) (hD : 0 < D) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ^ m * s ^ D = (2 * sin (π / m)) ^ m ∧
      ∀ h : ℕ, h ≤ D → 2 * sin (π * h / D) ≤ r * s ^ h := by
  let a := π / m
  let b := π / D
  let q := cos a / sin a
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have ha : a ∈ Ioo 0 π := ⟨div_pos pi_pos (zero_lt_one.trans hm'),
    div_lt_self pi_pos hm'⟩
  have ham : a * m = π := div_mul_cancel₀ _ (zero_lt_one.trans hm').ne'
  have hbd : b * D = π := div_mul_cancel₀ _ hd.ne'
  refine ⟨2 * sin a * exp (-q*a), exp (q*b), by positivity [sin_pos_of_pos_of_lt_pi ha.1 ha.2],
    exp_pos _, ?_, ?_⟩
  · rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
    have he : (m : ℝ) * (-q*a) + (D : ℝ) * (q*b) = 0 := by
      linear_combination q * hbd - q * ham
    rw [he, exp_zero, mul_one]
  · intro h hh
    have hh' : (h : ℝ) ≤ D := by exact_mod_cast hh
    have hx : π * h / D ∈ Icc 0 π :=
      ⟨div_nonneg (mul_nonneg pi_pos.le (Nat.cast_nonneg _)) hd.le,
       (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hh' pi_pos.le)⟩
    have hs := sin_le_tangent_exp hx ha
    rw [← exp_nat_mul, mul_assoc, ← exp_add]
    have he : -q*a + (h : ℝ) * (q*b) = q*(π*h/D - a) := by dsimp [b]; ring
    rw [he]
    change _ ≤ 2 * sin a * exp ((cos a / sin a) * _)
    linarith

/-- The homogeneous factor is at most one for every m ≥ 6. -/
theorem sine_degree_factor_le_one {m : ℕ} (hm : 6 ≤ m) : (2 * sin (π / m)) ^ m ≤ 1 := by
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < π / (m : ℝ) := div_pos pi_pos (by linarith)
  have hlo : -(π / 2) ≤ π / (m : ℝ) := by linarith [pi_pos]
  have hle : π / (m : ℝ) ≤ π/6 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm'
  have hs := sin_le_sin_of_le_of_le_pi_div_two hlo (by linarith [pi_pos] : π/6 ≤ π/2) hle
  rw [sin_pi_div_six] at hs
  exact pow_le_one₀ (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]))) (by linarith)

end Marcinkiewicz
