module

public import Marcinkiewicz.RandomEvaluation
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # The antipode of a grouplike word series

Multiplication of completed tensor series is convolution over cuts of a word.
The two possible first letters of a shuffle cancel adjacent cuts in the
convolution of the signed word reversal with a grouplike series.
-/

public section

namespace Marcinkiewicz

variable {ι : Type*}

/-- Coefficient of a product of two completed tensor series. -/
@[expose] def wordConvolution (x y : List ι → ℝ) (w : List ι) : ℝ :=
  ∑ k ∈ Finset.range (w.length + 1), x (w.take k) * y (w.drop k)

/-- Reversing generators of a word introduces one minus sign per generator. -/
@[expose] def wordAntipode (x : List ι → ℝ) (w : List ι) : ℝ :=
  (-1) ^ w.length * x w.reverse

private def signedCuts (x : List ι → ℝ) (revPrefix w : List ι) : ℝ :=
  ∑ k ∈ Finset.range (w.length + 1),
    (-1) ^ k * x ((w.take k).reverse ++ revPrefix) * x (w.drop k)

private theorem signedCuts_cons (x : List ι → ℝ) (revPrefix : List ι) (a : ι) (w : List ι) :
    signedCuts x revPrefix (a :: w) = x revPrefix * x (a :: w) - signedCuts x (a :: revPrefix) w := by
  simp only [signedCuts, List.length_cons, Finset.sum_range_succ', List.take_zero,
    List.reverse_nil, List.nil_append, pow_zero, one_mul, List.drop_zero, List.take_succ_cons,
    List.drop_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append, pow_succ,
    mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem signedCuts_partial {x : List ι → ℝ} (hx : IsGrouplike x)
    (a : ι) (revPrefix w : List ι) :
    signedCuts x (a :: revPrefix) w = ((shuffles revPrefix w).map fun v => x (a :: v)).sum := by
  induction w generalizing a revPrefix with
  | nil =>
    have h : shuffles revPrefix [] = [revPrefix] := by cases revPrefix <;> simp [shuffles]
    simp [signedCuts, h, hx.1]
  | cons b w ih =>
    rw [signedCuts_cons, ih, hx.2 (a :: revPrefix) (b :: w), shuffles]
    simp [List.map_append, List.map_map, List.sum_append, Function.comp_def]

/-- At every word the convolution of the signed reversal with a grouplike
series equals the tensor multiplicative unit. -/
theorem wordAntipode_mul {x : List ι → ℝ} (hx : IsGrouplike x) (w : List ι) :
    wordConvolution (wordAntipode x) x w = if w.isEmpty then 1 else 0 := by
  have hc : wordConvolution (wordAntipode x) x w = signedCuts x [] w := by
    unfold wordConvolution wordAntipode signedCuts
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [List.length_take, min_eq_left hk']
  rw [hc]
  cases w with
  | nil => simp [signedCuts, hx.1]
  | cons a w => simp [signedCuts_cons, signedCuts_partial hx, shuffles, hx.1]

/-- Pair the formal shuffle of two words with arbitrary real coefficients. -/
private def shufflePair (f : List ι → ℝ) (u v : List ι) := ((shuffles u v).map f).sum
private theorem shufflePair_nil_left (f : List ι → ℝ) (v : List ι) : shufflePair f [] v = f v := by
  simp [shufflePair, shuffles]
private theorem shufflePair_nil_right (f : List ι → ℝ) (u : List ι) : shufflePair f u [] = f u := by
  cases u <;> simp [shufflePair, shuffles]
private theorem shufflePair_cons (f : List ι → ℝ) (c d : ι) (u v : List ι) :
    shufflePair f (c::u) (d::v) =
      shufflePair (fun w => f (c::w)) u (d::v) + shufflePair (fun w => f (d::w)) (c::u) v := by
  simp [shufflePair, shuffles, List.map_append, List.map_map, List.sum_append, Function.comp_def]

/-- Group interleavings by the source of their last letter. The defining
recursion for shuffles instead groups by the first letter. -/
private theorem shufflePair_snoc (f : List ι → ℝ) (a b : ι) (u v : List ι) :
    shufflePair f (u ++ [a]) (v ++ [b]) =
      shufflePair (fun w => f (w ++ [a])) u (v ++ [b]) +
      shufflePair (fun w => f (w ++ [b])) (u ++ [a]) v := by
  cases u with
  | nil =>
    cases v with
    | nil => simp [shufflePair_cons, shufflePair_nil_right, shufflePair_nil_left, add_comm]
    | cons d v =>
      simp only [List.nil_append, List.cons_append, shufflePair_cons, shufflePair_nil_left]
      rw [show shufflePair (fun w => f (d::w)) [a] (v ++ [b]) = _ from
        shufflePair_snoc (fun w => f (d::w)) a b [] v]
      simp only [List.nil_append, shufflePair_nil_left]
      ring
  | cons c u =>
    cases v with
    | nil =>
      simp only [List.nil_append, List.cons_append, shufflePair_cons, shufflePair_nil_right]
      rw [show shufflePair (fun w => f (c::w)) (u ++ [a]) [b] = _ from
        shufflePair_snoc (fun w => f (c::w)) a b u []]
      simp only [List.nil_append, shufflePair_nil_right]
      ring
    | cons d v =>
      simp only [List.cons_append, shufflePair_cons]
      rw [show shufflePair (fun w => f (c::w)) (u ++ [a]) (d :: (v ++ [b])) = _ from
        shufflePair_snoc (fun w => f (c::w)) a b u (d::v)]
      rw [show shufflePair (fun w => f (d::w)) (c :: (u ++ [a])) (v ++ [b]) = _ from
        shufflePair_snoc (fun w => f (d::w)) a b (c::u) v]
      simp only [List.cons_append]
      ring
termination_by u.length + v.length

private theorem shufflePair_reverse (f : List ι → ℝ) (u v : List ι) :
    shufflePair f u.reverse v.reverse = shufflePair (fun w => f w.reverse) u v := by
  induction u, v using shuffles.induct generalizing f with
  | case1 v => simp [shufflePair_nil_left]
  | case2 a u => simp [shufflePair_nil_right]
  | case3 a u b v ih₁ ih₂ =>
    rw [List.reverse_cons, List.reverse_cons, shufflePair_snoc, shufflePair_cons]
    have h₁ := ih₁ (fun w => f (w ++ [a]))
    have h₂ := ih₂ (fun w => f (w ++ [b]))
    simp only [List.reverse_cons] at h₁ h₂ ⊢
    rw [h₁, h₂]

/-- Reversal preserves the grouplike equations because it preserves shuffles. -/
theorem IsGrouplike.reverse {x : List ι → ℝ} (hx : IsGrouplike x) :
    IsGrouplike (fun w => x w.reverse) := by
  refine ⟨hx.1, fun u v => ?_⟩
  exact (hx.2 u.reverse v.reverse).trans (shufflePair_reverse x u v)

/-- The signed reversal is also a right inverse under word convolution. -/
theorem mul_wordAntipode {x : List ι → ℝ} (hx : IsGrouplike x) (w : List ι) :
    wordConvolution x (wordAntipode x) w = if w.isEmpty then 1 else 0 := by
  let y (v : List ι) := x v.reverse
  have hc : wordConvolution x (wordAntipode x) w =
      (-1) ^ w.length * wordConvolution (wordAntipode y) y w := by
    simp only [wordConvolution, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ w.length * (-1) ^ k = (-1) ^ (w.length - k) := by
      calc
        _ = ((-1 : ℝ) ^ (w.length - k) * (-1) ^ k) * (-1) ^ k := by
          rw [← pow_add (-1 : ℝ) (w.length - k) k, Nat.sub_add_cancel hk']
        _ = _ := by rw [mul_assoc, ← mul_pow]; simp
    simp only [wordAntipode, y, List.length_take_of_le hk', List.length_drop, List.reverse_reverse]
    rw [← hsign]
    ring
  rw [hc, wordAntipode_mul hx.reverse]
  cases w <;> simp

/-- Cutting a word at a position parametrizes the fiber of concatenation over it. -/
private def cutEquiv (w : List ι) :
    Fin (w.length + 1) ≃ {p : List ι × List ι // p.1 ++ p.2 = w} where
  toFun k := ⟨(w.take k, w.drop k), List.take_append_drop ..⟩
  invFun p := ⟨p.val.1.length, by
    have h := congrArg List.length p.property
    rw [List.length_append] at h
    omega⟩
  left_inv k := Fin.ext (List.length_take_of_le (Nat.le_of_lt_succ k.isLt))
  right_inv := by
    rintro ⟨⟨u,v⟩, rfl⟩
    exact Subtype.ext (Prod.ext List.take_append_length List.drop_append_length)

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- Absolute word evaluations carry concatenation convolution to multiplication. -/
theorem hasSum_wordConvolution_eval [CompleteSpace B] (N : ι → B) (x y : List ι → ℝ)
    (hx : Summable (fun w : List ι => ‖x w • (w.map N).prod‖))
    (hy : Summable (fun w : List ι => ‖y w • (w.map N).prod‖)) :
    HasSum (fun w => wordConvolution x y w • (w.map N).prod)
      ((∑' u : List ι, x u • (u.map N).prod) * (∑' v : List ι, y v • (v.map N).prod)) := by
  let f (p : List ι × List ι) :=
    (x p.1 • (p.1.map N).prod) * (y p.2 • (p.2.map N).prod)
  have hp : HasSum f ((∑' u : List ι, x u • (u.map N).prod) * ∑' v : List ι, y v • (v.map N).prod) :=
    (tsum_mul_tsum_of_summable_norm hx hy).symm ▸ (summable_mul_of_summable_norm hx hy).hasSum
  refine (hp.tsum_fiberwise (fun p => p.1 ++ p.2)).congr_fun (fun w => ?_)
  change _ = ∑' p : {p : List ι × List ι // p.1 ++ p.2 = w}, f p.val
  rw [← (cutEquiv w).tsum_eq (fun p => f p.val), tsum_fintype, wordConvolution, Finset.sum_smul,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  change (x (w.take k) * y (w.drop k)) • (w.map N).prod =
    (x (w.take k) • ((w.take k).map N).prod) * (y (w.drop k) • ((w.drop k).map N).prod)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← List.prod_append, ← List.map_append,
    List.take_append_drop]

variable [StarRing B]

private theorem star_word_eval (N : ι → B) (hN : ∀ i, star (N i) = -N i) (w : List ι) :
    star (w.map N).prod = ((-1 : ℝ) ^ w.length) • (w.reverse.map N).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [List.reverse_cons, List.map_append, List.prod_append, star_mul, ih, hN,
      pow_succ]

/-- At skew-adjoint generators, every absolutely convergent evaluation of a
grouplike series is unitary. Each antipode term is the adjoint of the term at
the reversed word, so the antipode series converges under the same hypothesis. -/
theorem unitary_of_grouplike_eval [CompleteSpace B] [StarModule ℝ B] [NormedStarGroup B]
    (N : ι → B) (hN : ∀ i, star (N i) = -N i)
    {x : List ι → ℝ} (hx : IsGrouplike x)
    (hs : Summable (fun w : List ι => ‖x w • (w.map N).prod‖)) :
    (∑' w : List ι, x w • (w.map N).prod) ∈ unitary B := by
  classical
  let f (w : List ι) := x w • (w.map N).prod
  let g (w : List ι) := wordAntipode x w • (w.map N).prod
  let rev : List ι ≃ List ι := ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
  have term (w : List ι) : g (rev w) = star (f w) := by
    simp [rev, g, f, wordAntipode, star_smul, star_word_eval N hN, smul_smul, mul_comm]
  have hg : Summable (fun w => ‖g w‖) := by
    apply rev.summable_iff.mp
    exact hs.congr fun w => by simp only [Function.comp_apply, term, norm_star, f]
  have hstar : ∑' w, g w = star (∑' w, f w) := by
    rw [← rev.tsum_eq g, ← hs.of_norm.hasSum.star.tsum_eq]
    exact tsum_congr term
  have hunit : HasSum (fun w : List ι => (if w.isEmpty then (1 : ℝ) else 0) • (w.map N).prod) (1 : B) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := {([] : List ι)})
      (f := fun w : List ι => (if w.isEmpty then (1 : ℝ) else 0) • (w.map N).prod)
      (fun w hw => by cases w <;> simp_all)
    simpa using h
  change (∑' w, f w) ∈ unitary B
  rw [Unitary.mem_iff, ← hstar]
  constructor
  · have h := hasSum_wordConvolution_eval N (wordAntipode x) x hg hs
    simp only [wordAntipode_mul hx] at h
    exact h.unique hunit
  · have h := hasSum_wordConvolution_eval N x (wordAntipode x) hs hg
    simp only [mul_wordAntipode hx] at h
    exact h.unique hunit

open MeasureTheory

/-- Under the full expected-exponential hypothesis, skew-adjoint letters give
a unitary matrix (or Banach star-algebra element) almost surely. -/
theorem ae_unitary_word_evaluation {V Ω : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [CompleteSpace B] [StarModule ℝ B] [NormedStarGroup B]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : ι → B) (hN : ∀ i, star (N i) = -N i) :
    ∀ᵐ ω ∂μ, (∑' w : List ι, X ω w • (w.map N).prod) ∈ unitary B := by
  filter_upwards [hg, (random_word_evaluation b A X hg hi he N).1] with ω hx hs
  exact unitary_of_grouplike_eval N hN hx hs

end Marcinkiewicz
