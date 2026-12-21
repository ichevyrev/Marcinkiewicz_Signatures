module

public import Marcinkiewicz.MatrixAction
public import Marcinkiewicz.EvaluateExponential
public import Marcinkiewicz.ShuffleMoments
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Evaluation of the coproduct of a grouplike word series -/

public section

namespace Marcinkiewicz

private theorem hasSum_count_smul {α E : Type*} [BEq α] [LawfulBEq α] [NormedAddCommGroup E]
    (l : List α) (f : α → E) :
    HasSum (fun a => l.count a • f a) (l.map f).sum := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    convert! (hasSum_ite_eq a (f a)).add ih using 1
    ext b
    by_cases h : a = b
    · subst b; simp [add_smul, add_comm]
    · simp [h, Ne.symm h]

private theorem length_unshuffles {ι : Type*} (w : List ι) :
    (unshuffles w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [unshuffles]
  | cons i w ih => simp [unshuffles, ih, pow_succ, Nat.mul_two]

/-- Regroup the absolutely convergent coproduct expansion by its pair of word factors. -/
theorem hasSum_unshuffles_of_grouplike {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : List ι → ℝ) (hg : IsGrouplike x) (K : List ι × List ι → E)
    (habs : Summable (fun w : List ι => |x w| *
      ((unshuffles w).map (fun p => ‖K p‖)).sum)) :
    HasSum (fun w : List ι => x w • ((unshuffles w).map K).sum)
      (∑' p : List ι × List ι, (x p.1 * x p.2) • K p) := by
  classical
  let f (w : List ι) (p : List ι × List ι) := (unshuffles w).count p • (x w • K p)
  have row_norm (w : List ι) : HasSum (fun p => ‖f w p‖)
      (|x w| * ((unshuffles w).map (fun p => ‖K p‖)).sum) := by
    have H := (hasSum_count_smul (unshuffles w) (fun p => ‖K p‖)).mul_left |x w|
    convert! H using 1
    funext p
    simp [f, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs, mul_left_comm]
  have hs : Summable (Function.uncurry f) := Summable.of_norm <|
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun w => (row_norm w).summable, habs.congr (fun w => (row_norm w).tsum_eq.symm)⟩
  have row (w : List ι) : HasSum (f w) (x w • ((unshuffles w).map K).sum) := by
    have H := (hasSum_count_smul (unshuffles w) K).const_smul (x w)
    simpa [f, smul_comm (x w)] using H
  have col (u v : List ι) : HasSum (fun w => f w (u,v)) ((x u * x v) • K (u,v)) := by
    rw [hg.2 u v]
    have H := (hasSum_count_smul (shuffles u v) x).smul_const (K (u,v))
    simpa only [f, count_shuffles, smul_assoc] using H
  have H := hs.hasSum.prod_fiberwise row
  have heq : ∑' wp, Function.uncurry f wp = ∑' p : List ι × List ι, (x p.1 * x p.2) • K p := by
    calc
      _ = ∑' w, ∑' p, f w p := hs.tsum_prod
      _ = ∑' p, ∑' w, f w p := hs.tsum_comm.symm
      _ = _ := tsum_congr fun ⟨u,v⟩ => (col u v).tsum_eq
  exact heq ▸ H

open scoped Matrix.Norms.L2Operator

/-- On an absolutely convergent grouplike word series, the two-sided matrix evaluation
is conjugation by the one-sided evaluation. The doubled radius controls the number
of unshuffle terms. -/
theorem hasSum_matrixAction_of_grouplike {ι d : Type*} [Fintype d] [DecidableEq d]
    (x : List ι → ℝ) (hg : IsGrouplike x) (N : ι → Matrix d d ℂ) (T : Matrix d d ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hN : ∀ i, ‖N i‖ ≤ r)
    (hx : Summable (fun w : List ι => (2 * r) ^ w.length * |x w|)) :
    HasSum (fun w : List ι => x w • ((w.map fun i => matrixAction (N i)).prod T))
      ((∑' w : List ι, x w • (w.map N).prod) * T *
        (∑' w : List ι, x w • (w.map N).prod).conjTranspose) := by
  classical
  let e := fun w : List ι => (w.map N).prod
  let y := fun w : List ι => x w • e w
  let K := fun p : List ι × List ι => e p.1 * T * (e p.2).conjTranspose
  let C := ‖(1 : Matrix d d ℂ)‖ ^ 2 * ‖T‖
  have he (w : List ι) : ‖e w‖ ≤ r ^ w.length * ‖(1 : Matrix d d ℂ)‖ :=
    norm_word_eval_le N hr hN w
  have hk (w : List ι) (p : List ι × List ι) (hp : p ∈ unshuffles w) :
      ‖K p‖ ≤ C * r ^ w.length := by
    have hu : w ∈ shuffles p.1 p.2 := List.count_pos_iff.mp
      ((count_shuffles p.1 p.2 w).symm ▸ List.count_pos_iff.mpr hp)
    rw [length_of_mem_shuffles _ _ hu, pow_add]
    calc
      _ ≤ ‖e p.1 * T‖ * ‖(e p.2).conjTranspose‖ := norm_mul_le _ _
      _ ≤ (‖e p.1‖ * ‖T‖) * ‖e p.2‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((r ^ p.1.length * ‖(1 : Matrix d d ℂ)‖) * ‖T‖) *
          (r ^ p.2.length * ‖(1 : Matrix d d ℂ)‖) := by gcongr <;> apply he
      _ = _ := by dsimp [C]; ring
  have hrow (w : List ι) : ((unshuffles w).map (fun p => ‖K p‖)).sum ≤ C * (2*r)^w.length := by
    have hb (a : ℝ) (ha : a ∈ (unshuffles w).map (fun p => ‖K p‖)) : a ≤ C * r ^ w.length := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact hk w p hp
    calc
      _ ≤ _ := List.sum_le_length_nsmul _ _ hb
      _ = _ := by simp [length_unshuffles, nsmul_eq_mul, mul_pow]; ring
  have hmajor := Summable.of_nonneg_of_le
    (g := fun w => |x w| * ((unshuffles w).map (fun p => ‖K p‖)).sum)
    (fun w => mul_nonneg (abs_nonneg _) (List.sum_nonneg fun a ha => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      exact norm_nonneg _))
    (f := fun w => (2*r)^w.length * |x w| * C)
    (fun w => (mul_le_mul_of_nonneg_left (hrow w) (abs_nonneg _)).trans_eq (by ring))
    (hx.mul_right C)
  have hy : Summable (fun w => ‖y w‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hx.mul_right ‖(1 : Matrix d d ℂ)‖)
    intro w
    calc
      _ = |x w| * ‖e w‖ := norm_smul _ _
      _ ≤ |x w| * (r ^ w.length * ‖(1 : Matrix d d ℂ)‖) := mul_le_mul_of_nonneg_left (he w) (abs_nonneg _)
      _ ≤ |x w| * ((2*r)^w.length * ‖(1 : Matrix d d ℂ)‖) := by gcongr; linarith
      _ = _ := by ring
  have hleft : Summable (fun w => ‖y w * T‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => norm_mul_le _ _) (hy.mul_right ‖T‖)
  have hstar : Summable (fun w => ‖star (y w)‖) := by simpa only [norm_star] using hy
  have hpair : ∑' p : List ι × List ι, (x p.1 * x p.2) • K p =
      (∑' w, y w) * T * (∑' w, y w).conjTranspose := by
    calc
      _ = ∑' p : List ι × List ι, (y p.1 * T) * star (y p.2) := by
        apply tsum_congr
        intro p
        simp [y, K, Matrix.star_eq_conjTranspose, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, mul_comm (x p.2) (x p.1)]
      _ = (∑' w, y w * T) * (∑' w, star (y w)) :=
        (tsum_mul_tsum_of_summable_norm hleft hstar).symm
      _ = _ := by rw [hy.of_norm.tsum_mul_right, ← tsum_star, Matrix.star_eq_conjTranspose]
  have H := hasSum_unshuffles_of_grouplike x hg K hmajor
  rw [hpair] at H
  simpa only [matrixAction_word, e, y, K] using H

end Marcinkiewicz
