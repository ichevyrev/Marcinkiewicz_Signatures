module

public import Marcinkiewicz.TensorEvaluationScaling
public import Marcinkiewicz.TraceDualBounds
public import Marcinkiewicz.SiteSupport

/-! # Bounds for the lower Lie filtration under collective evaluation

A word of k primitive factors costs at most k powers of the number of sites.
A separate finite power bounds the growth as the one-site tuple is dilated,
uniformly in the phase of the complex dilation.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {V d : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- First dilate the one-site generator tuple by a complex scalar, then form
its collective Lie representation on n tensor sites. -/
noncomputable def collectiveTuple (N : V →ₗ[ℝ] Matrix d d ℂ) (n : ℕ) (s : ℂ) :
    V →ₗ[ℝ] Matrix (Sites d n) (Sites d n) ℂ :=
  ((collectiveLie d n).toLinearMap.restrictScalars ℝ).comp (s • N)

theorem lift_collectiveTuple_lie (N : V →ₗ[ℝ] Matrix d d ℂ) (n : ℕ) (s : ℂ)
    {H : TensorAlgebra ℝ V} (hH : H ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))) :
    TensorAlgebra.lift ℝ (collectiveTuple N n s) H = collectiveLie d n (TensorAlgebra.lift ℝ (s • N) H) :=
  lift_comp_lieHom_of_mem_lieSpan (s • N) (collectiveLie d n) hH

theorem lift_collectiveTuple_homogeneous (N : V →ₗ[ℝ] Matrix d d ℂ) (n : ℕ) (s : ℂ)
    {H : TensorAlgebra ℝ V} (hH : H ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ)))
    {t : ℕ} (ht : H ∈ (TensorAlgebra.ι ℝ : V →ₗ[ℝ] TensorAlgebra ℝ V).range ^ t) :
    TensorAlgebra.lift ℝ (collectiveTuple N n s) H = s ^ t • collectiveLie d n (TensorAlgebra.lift ℝ N H) := by
  rw [lift_collectiveTuple_lie _ _ _ hH, lift_smul_of_mem_generator_pow _ _ ht, map_smul]

private theorem add_growth {L M : ℕ} {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 1 ≤ R) :
    a * R^L + b * R^M ≤ (a+b) * R^(max L M) := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) hb)

/-- The norm of the evaluation at a dilated tuple has polynomial growth in
its dilation, with a bound independent of the complex phase. -/
theorem exists_bound_lift_complex_dilation (N : V →ₗ[ℝ] Matrix d d ℂ) (x : TensorAlgebra ℝ V) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ ‖s‖ →
      ‖TensorAlgebra.lift ℝ (s • N) x‖ ≤ C * ‖s‖^L := by
  induction x using TensorAlgebra.induction with
  | algebraMap a => exact ⟨0, ‖algebraMap ℝ (Matrix d d ℂ) a‖, norm_nonneg _, fun s _ => by simp⟩
  | ι v =>
    refine ⟨1, ‖N v‖, norm_nonneg _, fun s _ => ?_⟩
    simp [mul_comm, norm_smul]
  | add x y hx hy =>
    obtain ⟨l, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨max l m, a+b, add_nonneg ha hb, fun s hs => ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans ((add_le_add (hx _ hs) (hy _ hs)).trans (add_growth ha hb hs))
  | mul x y hx hy =>
    obtain ⟨l, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨l+m, a*b, mul_nonneg ha hb, fun s hs => ?_⟩
    rw [map_mul, pow_add]
    refine (norm_mul_le ..).trans ((mul_le_mul (hx _ hs) (hy _ hs) (norm_nonneg _)
      (mul_nonneg ha (by positivity))).trans_eq ?_)
    ring

private theorem traceDualOne_add (C D : Module.End ℂ (Matrix d d ℂ)) :
    traceDualOne (C+D) = traceDualOne C + traceDualOne D := map_add traceDualOneLinear C D

private theorem traceDualOne_real_smul (t : ℝ) (C : Module.End ℂ (Matrix d d ℂ)) :
    traceDualOne (t • C) = t • traceDualOne C := map_smul (traceDualOneLinear.restrictScalars ℝ) t C

private theorem traceDualOne_zero : traceDualOne (0 : Module.End ℂ (Matrix d d ℂ)) = 0 := map_zero traceDualOneLinear

variable [Nonempty d]

private theorem collective_word_bounds (N : V →ₗ[ℝ] Matrix d d ℂ)
    (w : List (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (s : ℂ), 1 ≤ ‖s‖ →
      let P := lieWordProduct w
      let g := collectiveTuple N n s
      ‖TensorAlgebra.lift ℝ g P‖ ≤ C * n ^ w.length * ‖s‖^L ∧
        ‖traceDualOne (tensorMatrixAction g P)‖ ≤ C * n ^ w.length * ‖s‖ ^ L := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, 1, zero_le_one, fun n s _ => by simp [lieWordProduct]⟩
  | append_singleton w H ih =>
    obtain ⟨l, a, ha, hw⟩ := ih
    obtain ⟨m, b, hb, hH⟩ := exists_bound_lift_complex_dilation N H
    refine ⟨l+m, a*(2*b), by positivity, fun n s hs => ?_⟩
    let g := collectiveTuple N n s
    let Z := TensorAlgebra.lift ℝ g H
    have hz : ‖Z‖ ≤ n * (b * ‖s‖ ^ m) := by
      change ‖TensorAlgebra.lift ℝ (collectiveTuple N n s) _‖ ≤ _
      rw [lift_collectiveTuple_lie _ _ _ H.property]
      exact (norm_collectiveLie_le _ n).trans (mul_le_mul_of_nonneg_left (hH s hs) (by positivity))
    have hword : lieWordProduct (w ++ [H]) = lieWordProduct w * (H : TensorAlgebra ℝ V) := by
      simp [lieWordProduct]
    let B := a * n ^ w.length * ‖s‖ ^ l
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hscale : B * (2 * (n * (b * ‖s‖^m))) =
        a * (2*b) * n ^ (w ++ [H]).length * ‖s‖ ^ (l+m) := by
      simp only [B, List.length_append, List.length_singleton, pow_succ, pow_add]
      ring
    constructor
    · rw [hword, map_mul, ← hscale]
      exact (norm_mul_le ..).trans (mul_le_mul (hw n s hs).1 (hz.trans (by
        linarith [show 0 ≤ (n : ℝ)*(b*‖s‖^m) by positivity])) (norm_nonneg _) hB)
    · rw [hword, map_mul, tensorMatrixAction_liePolynomial _ H.property, ← hscale]
      exact (norm_traceDualOne_mul_matrixAction_le _ _).trans
        (mul_le_mul (hw n s hs).2 (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity) hB)


/-- Both the ordinary evaluation of a filtration-k tensor and its trace-dual
evaluation grow as O(n^k R^L), with constants independent of the dimension of
the collective representation and of the phase of the dilation. -/
theorem exists_collective_filtration_bounds (N : V →ₗ[ℝ] Matrix d d ℂ) {k : ℕ}
    (P : TensorAlgebra ℝ V)
    (hP : P ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))).toSubmodule)^k) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (s : ℂ), 1 ≤ n → 1 ≤ ‖s‖ →
      let g := collectiveTuple N n s
      ‖TensorAlgebra.lift ℝ g P‖ ≤ C * n ^ k * ‖s‖^L ∧
        ‖traceDualOne (tensorMatrixAction g P)‖ ≤ C * n ^ k * ‖s‖ ^ L := by
  rw [← span_lieWordProduct_eq_filtration] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨l, a, ha, h⟩ := collective_word_bounds N w
    refine ⟨l, a, ha, fun n s hn hs => ?_⟩
    have hg : a * (n : ℝ)^w.length * ‖s‖^l ≤ a * n^k * ‖s‖^l := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast hn) hw) ha) (by positivity)
    exact ⟨(h n s hs).1.trans hg, (h n s hs).2.trans hg⟩
  | zero => exact ⟨0, 0, le_rfl, fun n s _ _ => by simp [traceDualOne_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨max l m, a+b, add_nonneg ha hb, fun n s hn hs => ?_⟩
    have h := add_growth (mul_nonneg ha (pow_nonneg (n.cast_nonneg (α := ℝ)) k))
      (mul_nonneg hb (pow_nonneg (n.cast_nonneg (α := ℝ)) k)) (L := l) (M := m) hs
    rw [← add_mul] at h
    simp only [map_add, traceDualOne_add]
    exact ⟨(norm_add_le ..).trans ((add_le_add (hx n s hn hs).1 (hy n s hn hs).1).trans h),
      (norm_add_le ..).trans ((add_le_add (hx n s hn hs).2 (hy n s hn hs).2).trans h)⟩
  | smul t x _ hx =>
    obtain ⟨l, a, ha, hx⟩ := hx
    refine ⟨l, ‖t‖*a, mul_nonneg (norm_nonneg _) ha, fun n s hn hs => ?_⟩
    simp only [map_smul, traceDualOne_real_smul, norm_smul]
    have hmul {u : ℝ} (hu : u ≤ a * (n : ℝ)^k * ‖s‖^l) :
        ‖t‖ * u ≤ ‖t‖ * a * (n : ℝ)^k * ‖s‖^l := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hu (norm_nonneg t)
    exact ⟨hmul (hx n s hn hs).1, hmul (hx n s hn hs).2⟩

end Marcinkiewicz.FiniteCutoff
