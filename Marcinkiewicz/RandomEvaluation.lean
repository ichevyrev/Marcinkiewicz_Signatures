module

public import Marcinkiewicz.WeightedLevels
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Evaluation of random grouplike series

The weighted absolute coordinate sum dominates every evaluation with bounded
letter norms. This gives almost-sure absolute convergence, square integrability,
and termwise expectation for a finite collection of Banach-algebra elements.
-/

public section

namespace Marcinkiewicz

open MeasureTheory Filter

variable {ι Ω V B : Type*}

/-- Grouping the absolute word series by length gives its weighted level sum. -/
theorem hasSum_weighted_words [Fintype ι] (x : List ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : Summable (fun n : ℕ => r ^ n * levelNorm x n)) :
    HasSum (fun w : List ι => r ^ w.length * |x w|) (∑' n : ℕ, r ^ n * levelNorm x n) := by
  let f := fun u : Σ n, Fin n → ι => r ^ u.1 * |x (List.ofFn u.2)|
  have hrow (n : ℕ) : ∑' u : Fin n → ι, f ⟨n,u⟩ = r ^ n * levelNorm x n := by
    simp [f, levelNorm, Finset.mul_sum]
  have hs : Summable f := (summable_sigma_of_nonneg
    (fun u => mul_nonneg (pow_nonneg hr _) (abs_nonneg _))).mpr
      ⟨fun _ => (hasSum_fintype _).summable, h.congr (fun n => (hrow n).symm)⟩
  have he := (List.equivSigmaTuple (α := ι)).symm.hasSum_iff
    (f := fun w : List ι => r ^ w.length * |x w|) (a := ∑' n : ℕ, r ^ n * levelNorm x n)
  have hf := h.hasSum.sigma_of_hasSum (f := f)
    (fun n => (hrow n) ▸ (hasSum_fintype _).summable.hasSum) hs
  apply he.mp
  simpa only [Function.comp_def, List.equivSigmaTuple_symm_apply, List.length_ofFn, f]
    using hf

private theorem norm_eval_word_le [NormedRing B] (N : ι → B) {r : ℝ} (hr : 0 ≤ r)
    (hN : ∀ i, ‖N i‖ ≤ r) (w : List ι) :
    ‖(w.map N).prod‖ ≤ (1 + ‖(1 : B)‖) * r ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ ≤ ‖N i‖ * ‖(w.map N).prod‖ := norm_mul_le _ _
      _ ≤ r * ((1 + ‖(1 : B)‖) * r ^ w.length) :=
        mul_le_mul (hN i) ih (norm_nonneg _) hr
      _ = _ := by rw [pow_succ]; ring

/-- At every finite choice of letters, the random word series converges
absolutely almost surely, has square-integrable sum, and its expectation is
the series of the evaluated expected word coordinates. -/
theorem random_word_evaluation
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedRing B] [NormedSpace ℝ B] [CompleteSpace B]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : ι → B) :
    (∀ᵐ ω ∂μ, Summable (fun w : List ι => ‖X ω w • (w.map N).prod‖)) ∧
    MemLp (fun ω => ∑' w : List ι, X ω w • (w.map N).prod) 2 μ ∧
    HasSum (fun w : List ι => (∫ ω, X ω w ∂μ) • (w.map N).prod)
      (∫ ω, ∑' w : List ι, X ω w • (w.map N).prod ∂μ) := by
  classical
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let r := 1 + ∑ i, ‖N i‖
  let c := 1 + ‖(1 : B)‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN (i : ι) : ‖N i‖ ≤ r :=
    (Finset.single_le_sum (f := fun j => ‖N j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [r]; linarith)
  let F := fun (w : List ι) ω => X ω w • (w.map N).prod
  let G := fun (w : List ι) ω => c * (r ^ w.length * |X ω w|)
  let T := fun ω => c * ∑' n : ℕ, r ^ n * levelNorm (X ω) n
  obtain ⟨hs, hL⟩ := weighted_levelNorm_of_expected_exp b A hg hi he hr
  have hT : MemLp T 2 μ := hL.const_mul c
  have hG : ∀ᵐ ω ∂μ, HasSum (fun w => G w ω) (T ω) := hs.mono fun ω hx =>
    (hasSum_weighted_words _ hr.le hx).mul_left c
  have hbound (w : List ι) (ω : Ω) : ‖F w ω‖ ≤ G w ω := by
    calc
      _ = |X ω w| * ‖(w.map N).prod‖ := norm_smul _ _
      _ ≤ |X ω w| * (c * r ^ w.length) :=
        mul_le_mul_of_nonneg_left (norm_eval_word_le N hr.le hN w) (abs_nonneg _)
      _ = _ := by dsimp [G]; ring
  have hnorm : ∀ᵐ ω ∂μ, Summable (fun w => ‖F w ω‖) := hG.mono fun ω hsum =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbound w ω) hsum.summable
  have hF (w : List ι) : Integrable (F w) μ := (hi w).smul_const _
  have hsum : ∀ᵐ ω ∂μ, HasSum (fun w => F w ω) (∑' w, F w ω) :=
    hnorm.mono fun ω hω => hω.of_norm.hasSum
  refine ⟨hnorm, hT.of_le ?_ ?_, ?_⟩
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (List ι))) _ hsum
    intro s
    exact (integrable_finsetSum s (fun w _ => hF w)).aestronglyMeasurable
  · filter_upwards [hnorm, hG] with ω hω hGω
    calc
      ‖∑' w, F w ω‖ ≤ ∑' w, ‖F w ω‖ := norm_tsum_le_tsum_norm hω
      _ ≤ ∑' w, G w ω := hω.tsum_le_tsum (fun w => hbound w ω) hGω.summable
      _ = T ω := hGω.tsum_eq
      _ ≤ ‖T ω‖ := le_abs_self _
  · have hGT : Integrable (fun ω => ∑' w, G w ω) μ :=
      (hT.integrable (by norm_num)).congr (hG.mono fun ω hw => hw.tsum_eq.symm)
    have hmoment := hasSum_integral_of_dominated_convergence G
      (fun w => (hF w).aestronglyMeasurable) (fun w => ae_of_all _ (hbound w))
      (hG.mono fun _ hw => hw.summable) hGT hsum
    simpa only [F, integral_smul_const] using hmoment

end Marcinkiewicz
