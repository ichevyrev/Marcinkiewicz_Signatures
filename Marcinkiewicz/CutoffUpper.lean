module

public import Marcinkiewicz.CutoffMeasurement
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! # Support of empirical measurements on tensor powers

The support body is the intersection of all scalar halfspaces certified by
one-site matrix order. Positive product measurements concentrate in any open
neighbourhood of this body, uniformly over entangled states.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter
open scoped Classical MatrixOrder Matrix.Norms.L2Operator Topology

variable {d o W : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Sum of vector-valued observations on a string of outcomes. -/
def observationSum (z : o → W) : (n : ℕ) → Sites o n → W
  | 0, _ => 0
  | n+1, a => observationSum z n a.1 + z a.2

/-- The empirical mean, set to zero for the empty outcome. -/
noncomputable def empiricalMean (z : o → W) (n : ℕ) (a : Sites o n) : W :=
  (n : ℝ)⁻¹ • observationSum z n a

omit [Fintype o] in
theorem map_observationSum (z : o → W) (l : W →L[ℝ] ℝ) (n : ℕ) (a : Sites o n) :
    l (observationSum z n a) = outcomeSum (fun u => l (z u)) n a := by
  induction n with
  | zero => simp [observationSum, outcomeSum]
  | succ n ih => simp only [observationSum, outcomeSum, map_add, ih]

omit [Fintype o] in
theorem norm_empiricalMean_le (z : o → W) {R : ℝ} (hR : 0 ≤ R) (hz : ∀ a, ‖z a‖ ≤ R)
    (n : ℕ) (a : Sites o n) : ‖empiricalMean z n a‖ ≤ R := by
  have hs (m : ℕ) (v : Sites o m) : ‖observationSum z m v‖ ≤ m * R := by
    induction m with
    | zero => simp [observationSum]
    | succ m ih =>
      rw [observationSum, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (ih v.1) (hz v.2))
  cases n with
  | zero => simpa [empiricalMean] using hR
  | succ n =>
    rw [empiricalMean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * (((n+1 : ℕ) : ℝ) * R) :=
        mul_le_mul_of_nonneg_left (hs _ a) (by positivity)
      _ = R := inv_mul_cancel_left₀ (by positivity) _

/-- The convex support determined by the one-site expected observables. -/
def Measurement.jointBody (E : Measurement o d) (z : o → W) : Set W :=
  {x | ∀ (l : W →L[ℝ] ℝ) (h : ℝ), E.integrate (fun u => l (z u)) ≤ h • 1 → l x ≤ h}

private theorem Measurement.integrate_finset_sum (E : Measurement o d) {ι : Type*}
    (s : Finset ι) (f : ι → o → ℝ) :
    E.integrate (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, E.integrate (f i) := by
  simp only [Measurement.integrate, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Any compact set disjoint from the one-site joint body receives vanishing mass in
operator norm. Each member of a finite separating halfspace cover obeys the explicit
exponential matrix bound of `Measurement.exists_halfspace_norm_bound`. -/
theorem Measurement.tendsto_norm_outside (E : Measurement o d) (z : o → W)
    (K : Set W) (hK : IsCompact K) (hsep : ∀ x ∈ K, x ∉ E.jointBody z) :
    Tendsto (fun n : ℕ => ‖(E.product n).integrate (fun a =>
      if empiricalMean z n a ∈ K then 1 else 0)‖) atTop (𝓝 0) := by
  classical
  have hpoint (x : K) : ∃ (l : W →L[ℝ] ℝ) (h : ℝ),
      E.integrate (fun a => l (z a)) ≤ h • 1 ∧ h < l x := by
    by_contra! hno
    exact hsep x x.property hno
  choose l h hu hlt using hpoint
  let c (x : K) := (h x + l x x)/2
  have hc (x : K) : h x < c x := by dsimp [c]; linarith [hlt x]
  let U (x : K) := {v : W | c x < l x v}
  have hopen (x : K) : IsOpen (U x) := isOpen_lt continuous_const (l x).continuous
  obtain ⟨S, hcover⟩ := hK.elim_finite_subcover U hopen (fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, show c ⟨x, hx⟩ < l ⟨x, hx⟩ x by dsimp [c]; linarith [hlt ⟨x, hx⟩]⟩)
  let A (x : K) (n : ℕ) := (E.product n).integrate (fun a =>
    if (n : ℝ)*c x ≤ outcomeSum (fun u => l x (z u)) n a then 1 else 0)
  have hlim (x : K) : Tendsto (fun n => ‖A x n‖) atTop (𝓝 0) := by
    obtain ⟨γ, hγ, hγbound⟩ := E.exists_halfspace_norm_bound (fun u => l x (z u)) (hu x) (hc x)
    exact squeeze_zero (fun _ => norm_nonneg _) hγbound
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hγ))
  have hsum : Tendsto (fun n => ∑ x ∈ S, ‖A x n‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun x _ => hlim x)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsum
  filter_upwards [eventually_gt_atTop 0] with n hn
  let e (x : K) (a : Sites o n) : ℝ :=
    if (n : ℝ)*c x ≤ outcomeSum (fun u => l x (z u)) n a then 1 else 0
  have he (x : K) (a : Sites o n) : 0 ≤ e x a := by dsimp [e]; split_ifs <;> norm_num
  have hχ (a : Sites o n) : (if empiricalMean z n a ∈ K then (1:ℝ) else 0) ≤ ∑ x ∈ S, e x a := by
    split_ifs with ha
    · obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp (hcover ha)
      have hh : c x < ((n : ℝ)⁻¹ * outcomeSum (fun u => l x (z u)) n a) := by
        simpa [U, empiricalMean, map_observationSum] using hv
      have hh' : (n : ℝ)*c x ≤ outcomeSum (fun u => l x (z u)) n a := by
        rw [← div_eq_inv_mul, lt_div_iff₀ (by exact_mod_cast hn)] at hh
        simpa [mul_comm] using hh.le
      exact (by simp [e, hh'] : (1 : ℝ) ≤ e x a).trans (Finset.single_le_sum (fun j _ => he j a) hx)
    · exact Finset.sum_nonneg fun x _ => he x a
  have horder := (E.product n).integrate_mono hχ
  rw [Measurement.integrate_finset_sum] at horder
  have hpos := (E.product n).integrate_nonneg
    (f := fun a => if empiricalMean z n a ∈ K then 1 else 0) (fun _ => by split_ifs <;> norm_num)
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg horder hpos).trans (norm_sum_le _ _)

omit [NormedSpace ℝ W] in
private theorem compact_majorant (C S : Set W) (hC : IsCompact C) (q : W → ℝ)
    (hq : Continuous q) {M : ℝ} (hM : ∀ x ∈ S, q x ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Set W) (b : ℝ), IsCompact K ∧ (∀ x ∈ K, x ∉ S) ∧ 0 ≤ b ∧
      ∀ x ∈ C, q x ≤ M+δ + b * (if x ∈ K then 1 else 0) := by
  obtain ⟨B, hB⟩ := hC.bddAbove_image hq.continuousOn
  let K := C ∩ {v | M+δ ≤ q v}
  refine ⟨K, max 0 (B-(M+δ)), hC.inter_right (isClosed_le continuous_const hq), ?_, le_max_left _ _, ?_⟩
  · intro x hx hS
    have := hM x hS
    have : M + δ ≤ q x := hx.2
    linarith
  · intro x hx
    split_ifs with hk
    · have hBound := hB (Set.mem_image_of_mem q hx)
      have := le_max_right (0:ℝ) (B-(M+δ))
      linarith
    · simp only [mul_zero, add_zero]
      exact le_of_not_ge fun h => hk ⟨hx, h⟩

private theorem Measurement.integrate_le_of_majorant (E : Measurement o d)
    (f χ : o → ℝ) (r b : ℝ) (hb : 0 ≤ b) (hχ : ∀ a, 0 ≤ χ a)
    (hmaj : ∀ a, f a ≤ r + b * χ a) :
    E.integrate f ≤ (r + b * ‖E.integrate χ‖) • 1 := by
  refine (E.integrate_mono hmaj).trans ?_
  rw [E.integrate_affine, add_smul, mul_smul]
  apply add_le_add le_rfl (smul_le_smul_of_nonneg_left _ hb)
  simpa only [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self
    (E.integrate χ) (IsSelfAdjoint.of_nonneg (E.integrate_nonneg hχ))

/-- Every continuous real statistic of the measured empirical coordinates has the
asymptotic upper scalar bound prescribed by its restriction to the one-site body. -/
theorem Measurement.eventually_integrate_empiricalMean_le [ProperSpace W] (E : Measurement o d)
    (z : o → W) (q : W → ℝ) (hq : Continuous q) {M : ℝ}
    (hM : ∀ x ∈ E.jointBody z, q x ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (E.product n).integrate (fun a => q (empiricalMean z n a)) ≤ (M+ε) • 1 := by
  let R := ∑ u, ‖z u‖
  let C := Metric.closedBall (0 : W) R
  have hC : IsCompact C := isCompact_closedBall _ _
  obtain ⟨K, b, hK, hsep, hb, hmajor⟩ := compact_majorant C _ hC q hq hM (half_pos hε)
  let χ (n : ℕ) (a : Sites o n) : ℝ := if empiricalMean z n a ∈ K then 1 else 0
  have hA : Tendsto (fun n => ‖(E.product n).integrate (χ n)‖) atTop (𝓝 0) :=
    E.tendsto_norm_outside z K hK hsep
  have ht := hA.const_mul b
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn
  have hdir (a : Sites o n) : empiricalMean z n a ∈ C := by
    apply mem_closedBall_zero_iff.mpr
    exact norm_empiricalMean_le z (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun u => Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ u)) n a
  have hχ (a : Sites o n) : 0 ≤ χ n a := by dsimp [χ]; split_ifs <;> norm_num
  have H := (E.product n).integrate_le_of_majorant (fun a => q (empiricalMean z n a))
    (χ n) (M+ε/2) b hb hχ (fun a => hmajor _ (hdir a))
  refine H.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  change b * ‖(E.product n).integrate (χ n)‖ < ε / 2 at hn
  linarith

end Marcinkiewicz.FiniteCutoff
