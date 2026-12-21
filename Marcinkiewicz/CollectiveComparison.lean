module

public import Marcinkiewicz.CollectiveCutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NoncommRing

/-! # Comparison of collective matrix products with compressed observables -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter
open scoped Kronecker Matrix.Norms.L2Operator Topology

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- The intensive normalization of a collective generator. -/
noncomputable def collectiveMean (x : Matrix d d ℂ) (n : ℕ) : Matrix (Sites d n) (Sites d n) ℂ :=
  (n : ℝ)⁻¹ • collectiveLie d n x

theorem norm_collectiveMean_le (x : Matrix d d ℂ) (n : ℕ) : ‖collectiveMean x n‖ ≤ ‖x‖ := by
  rcases n with _ | n
  · simp [collectiveMean]
  · rw [collectiveMean, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_collectiveLie_le x _) (by positivity)).trans_eq
      (inv_mul_cancel_left₀ (by positivity) _)

private theorem commutator_tensor_step {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
    (X : Matrix a a ℂ) (Y : Matrix b b ℂ) (A : Matrix c c ℂ) (B : Matrix d d ℂ)
    (u : Matrix a c ℂ) (v : Matrix b d ℂ) :
    (X ⊗ₖ 1 + 1 ⊗ₖ Y) * (u ⊗ₖ v) - (u ⊗ₖ v) * (A ⊗ₖ 1 + 1 ⊗ₖ B) =
      (X * u - u * A) ⊗ₖ v + u ⊗ₖ (Y * v - v * B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp [sub_mul, mul_sub]
  ring

theorem collective_difference_eq_tensorTangent (v : Matrix e d ℂ) (B : Matrix e e ℂ)
    (A : Matrix d d ℂ) (n : ℕ) :
    collectiveLie e n B * tensorEmbedding v n - tensorEmbedding v n * collectiveLie d n A =
      tensorTangent v (B*v-v*A) n := by
  induction n with
  | zero => simp [collectiveLie, tensorTangent]
  | succ n ih =>
    have H := commutator_tensor_step (collectiveLie e n B) B (collectiveLie d n A) A (tensorEmbedding v n) v
    rw [ih] at H
    exact H

/-- An isometric compression intertwines a one-site observable with its compression on
tensor powers up to an error tending to zero after division by the site count. -/
theorem tendsto_collectiveMean_intertwiner (v : Matrix e d ℂ) (hv : v.conjTranspose*v = 1)
    (B : Matrix e e ℂ) (A : Matrix d d ℂ) (hA : v.conjTranspose*B*v = A) :
    Tendsto (fun n => ‖collectiveMean B n * tensorEmbedding v n -
      tensorEmbedding v n * collectiveMean A n‖) atTop (𝓝 0) := by
  let D := B*v-v*A
  have hd : v.conjTranspose * D = 0 := by
    rw [show D = B*v-v*A from rfl, Matrix.mul_sub, ← Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hv,
      Matrix.one_mul, sub_self]
  let a (n : ℕ) := ‖collectiveMean B n * tensorEmbedding v n - tensorEmbedding v n * collectiveMean A n‖
  have ha (n : ℕ) : a n = (n : ℝ)⁻¹ * ‖tensorTangent v D n‖ := by
    simp only [a, collectiveMean, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      collective_difference_eq_tensorTangent, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹), D]
  have hsq (n : ℕ) (hn : 0 < n) : (a n)^2 ≤ (n : ℝ)⁻¹ * ‖D‖^2 := by
    have H := norm_tensorTangent_sq_le v D hv hd n
    rw [ha, mul_pow]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ((n : ℝ)⁻¹)^2 * ((n:ℝ) * ‖D‖^2) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = _ := by field_simp
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ‖D‖^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (‖D‖^2)
  have H : Tendsto (fun n => (a n)^2) atTop (𝓝 0) := squeeze_zero' (.of_forall fun _ => sq_nonneg _)
    ((eventually_gt_atTop 0).mono hsq) hlim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, a] using
    Real.continuous_sqrt.continuousAt.tendsto.comp H

private theorem opNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
  by_contra! hgt
  nlinarith [mul_pos (sub_pos.mpr hgt) (zero_lt_one.trans hgt)]

/-- Every fixed word in normalized collective matrices has a dimension-independent bound. -/
theorem norm_collectiveMean_word_le (w : List (Matrix d d ℂ)) (n : ℕ) :
    ‖(w.map (fun x => collectiveMean x n)).prod‖ ≤ (w.map norm).prod := by
  induction w with
  | nil => exact opNorm_one_le _
  | cons a w ih =>
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_collectiveMean_le a n) ih
      (norm_nonneg _) (norm_nonneg _))

private theorem word_error_step {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (a b : Matrix i i ℂ) (A B : Matrix j j ℂ) (v : Matrix i j ℂ) :
    ‖(a*b)*v - v*(A*B)‖ ≤ ‖a‖ * ‖b*v-v*B‖ + ‖a*v-v*A‖ * ‖B‖ := by
  have H : (a*b)*v - v*(A*B) = a*(b*v-v*B)+(a*v-v*A)*B := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [H]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))

/-- The approximate intertwining property holds for every ordered word, with length
and one-site operator norms fixed as the tensor power tends to infinity. -/
theorem tendsto_collectiveMean_word_intertwiner (v : Matrix e d ℂ) (hv : v.conjTranspose*v = 1)
    {ι : Type*} (B : ι → Matrix e e ℂ) (A : ι → Matrix d d ℂ)
    (hA : ∀ i, v.conjTranspose * B i * v = A i) (w : List ι) :
    Tendsto (fun n => ‖(w.map (fun i => collectiveMean (B i) n)).prod * tensorEmbedding v n -
      tensorEmbedding v n * (w.map (fun i => collectiveMean (A i) n)).prod‖) atTop (𝓝 0) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    let K := ((w.map A).map norm).prod
    have hword (n : ℕ) : ‖(w.map (fun j => collectiveMean (A j) n)).prod‖ ≤ K := by
      simpa only [K, List.map_map, Function.comp_def] using norm_collectiveMean_word_le (w.map A) n
    have hi := tendsto_collectiveMean_intertwiner v hv (B i) (A i) (hA i)
    have hlim := (ih.const_mul ‖B i‖).add (hi.mul_const K)
    rw [mul_zero, zero_mul, add_zero] at hlim
    apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
    intro n
    exact (word_error_step (collectiveMean (B i) n) _ (collectiveMean (A i) n) _
      (tensorEmbedding v n)).trans (add_le_add
        (mul_le_mul_of_nonneg_right (norm_collectiveMean_le (B i) n) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hword n) (norm_nonneg _)))

/-- An ordered product in the actual collective observables agrees asymptotically in
operator norm with the compression of the corresponding word before dilation. -/
theorem tendsto_collectiveMean_word_compression (v : Matrix e d ℂ) (hv : v.conjTranspose*v = 1)
    {ι : Type*} (B : ι → Matrix e e ℂ) (A : ι → Matrix d d ℂ)
    (hA : ∀ i, v.conjTranspose * B i * v = A i) (w : List ι) :
    Tendsto (fun n => ‖(tensorEmbedding v n).conjTranspose *
      (w.map (fun i => collectiveMean (B i) n)).prod * tensorEmbedding v n -
      (w.map (fun i => collectiveMean (A i) n)).prod‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_collectiveMean_word_intertwiner v hv B A hA w)
  intro n
  let V := tensorEmbedding v n
  let a := (w.map (fun i => collectiveMean (A i) n)).prod
  let b := (w.map (fun i => collectiveMean (B i) n)).prod
  have hV : V.conjTranspose*V = 1 := tensorEmbedding_isometry v hv n
  have hnorm : ‖V.conjTranspose‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    have H := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [hV] at H
    nlinarith [opNorm_one_le (Sites d n), norm_nonneg V]
  change ‖V.conjTranspose*b*V-a‖ ≤ ‖b*V-V*a‖
  have he : V.conjTranspose*(b*V-V*a) = V.conjTranspose*b*V-a := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [← he]
  apply (Matrix.l2_opNorm_mul _ _).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (b*V-V*a))

end Marcinkiewicz.FiniteCutoff
