module

public import Marcinkiewicz.CutoffBody
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Integer site multiplicities for separated tensor degrees

Taking T = log B makes the Gaussian weights proportional to integers. A list
containing these multiplicities implements the support function by finitely
many independent tensor sites.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Number of sites carrying the scale B^(2s), up to a common normalization. -/
def siteCount (B n : ℕ) (s : Fin n) : ℕ := B ^ (n^2 - s.val^2)

def scaleSchedule (B n : ℕ) : List (Fin n) :=
  (List.ofFn fun s : Fin n => List.replicate (siteCount B n s) s).flatten

theorem sum_scaleSchedule (B n : ℕ) (f : Fin n → ℝ) :
    ((scaleSchedule B n).map f).sum = ∑ s, (siteCount B n s : ℝ) * f s := by
  simp [scaleSchedule, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    List.sum_replicate, nsmul_eq_mul, Function.comp_def]

/-- A sufficiently large integer base gives the desired contraction for all directions. -/
theorem exists_integer_contraction_base (n : ℕ) {η : ℝ} (hη : 1 < η) :
    ∃ B : ℕ, 1 < B ∧ 1 + n * exp (-(log B)) ≤ η * (1 - n * exp (-(log B))) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (((1+η)*n)/(η-1)))
  have hb : (1 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hb0 : (0 : ℝ) < B := zero_lt_one.trans hb
  have hb' : (1+η)*(n : ℝ) < (B:ℝ)*(η-1) := (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hB)
  refine ⟨B, by exact_mod_cast hb, ?_⟩
  rw [exp_neg, exp_log hb0]
  field_simp [hb0.ne']
  nlinarith

/-- The support sum for the actual integer schedule. Its factor independent of
the direction cancels in every contraction estimate. -/
theorem scaleSchedule_norm_sum {B n : ℕ} (hB : 0 < B) (x : Fin n → X) :
    ((scaleSchedule B n).map fun s =>
      ‖∑ h : Fin n, ((B : ℝ)^(2*s.val)) ^ h.val • x h‖).sum =
      (B : ℝ)^(n^2) * degreeSupport (log B) (fun h => (B:ℝ)^(h.val^2) • x h) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hc (s : Fin n) : (siteCount B n s : ℝ) =
      (B:ℝ)^(n^2) * exp (-log B * (s.val : ℝ)^2) := by
    have hs : s.val^2 ≤ n^2 := Nat.pow_le_pow_left s.isLt.le _
    simp only [siteCount, Nat.cast_pow]
    conv_lhs => rw [← exp_log hb, ← exp_nat_mul]
    rw [show (B:ℝ)^(n^2) = exp ((n^2 : ℕ) * log B) by rw [exp_nat_mul, exp_log hb], ← exp_add]
    congr 1
    push_cast [Nat.cast_sub hs]
    ring
  have hp (s : Fin n) : (B : ℝ)^(2*s.val) = exp (2*log B*s.val) := by
    rw [show (B:ℝ)^(2*s.val) = exp ((2*s.val : ℕ) * log B) by rw [exp_nat_mul, exp_log hb]]
    congr 1
    push_cast
    ring
  rw [sum_scaleSchedule, degreeSupport, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hc, mul_assoc]
  congr 1
  rw [← Real.norm_of_nonneg (exp_pos (-log B * (s.val:ℝ)^2)).le, ← norm_smul, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [smul_smul, smul_smul, degreeKernel_factor, hp]
  congr 1
  have he : exp (-log B * (h.val : ℝ)^2) * (B : ℝ)^(h.val^2) = 1 := by
    rw [show (B:ℝ)^(h.val^2) = exp ((h.val^2 : ℕ) * log B) by rw [exp_nat_mul, exp_log hb], ← exp_add]
    convert! exp_zero using 2
    push_cast
    ring
  linear_combination -(exp (-log B * (s.val : ℝ)^2) * exp (2 * log B * s.val)^h.val) * he

end Marcinkiewicz.FiniteCutoff
