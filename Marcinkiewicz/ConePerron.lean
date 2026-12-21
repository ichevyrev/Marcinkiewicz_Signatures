module

public import Marcinkiewicz.PositivePowers
import Mathlib.Topology.MetricSpace.Sequences

/-! # A positive eigenmatrix at the spectral radius

For a positive map with spectral radius one, sum its damped orbit of the
identity and normalize by the trace. Positivity and the spectral radius
bound force the normalizing trace to tend to infinity as the damping tends
to one. Any limit of these trace-one matrices is a positive fixed point.
-/

public section

namespace Marcinkiewicz

open Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal Pointwise

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [OrderClosedTopology A]

omit [StarOrderedRing A] [Nontrivial A] [OrderClosedTopology A] in
private theorem positive_power_apply (F : A →L[ℂ] A)
    (hF : ∀ T, 0 ≤ T → 0 ≤ F T) (n : ℕ) {T : A} (hT : 0 ≤ T) :
    0 ≤ (F ^ n) T := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ']; exact hF _ ih

omit [OrderClosedTopology A] in
private theorem one_le_four_norm_power (F : A →L[ℂ] A)
    (hF : ∀ T, 0 ≤ T → 0 ≤ F T) (hr : spectralRadius ℂ F = 1) (n : ℕ) :
    1 ≤ 4 * ‖(F ^ n) 1‖ := by
  let G := PositiveLinearMap.mk₀ (F ^ n).toLinearMap (fun _ => positive_power_apply F hF n)
  have hnorm : ‖F ^ n‖ ≤ 4 * ‖(F ^ n) 1‖ := (F ^ n).opNorm_le_bound (by positivity)
    (fun x => norm_positive_map_apply_le G x)
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius F
  have hzn : ‖z‖ = 1 := by simpa [hr] using congrArg ENNReal.toReal he
  have hreal : (1 : ℝ) ≤ ‖F ^ n‖ := by
    simpa [norm_pow, hzn] using spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow F n hz)
  exact hreal.trans hnorm

private theorem exists_damped_orbit (F : A →L[ℂ] A)
    (hF : ∀ T, 0 ≤ T → 0 ≤ F T) (hr : spectralRadius ℂ F = 1)
    (tr : A →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) (htrace : ∀ T : A, 0 ≤ T → c * ‖T‖ ≤ tr T)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ Y : A, 0 ≤ Y ∧ Y = 1 + t • F Y ∧ c/4 * (1-t)⁻¹ ≤ tr Y := by
  let y (n : ℕ) := t ^ n • (F ^ n) (1 : A)
  have hrad : spectralRadius ℂ F ≤ 1 := hr.le
  have hsum := summable_damped_norm_powers (A := A →L[ℂ] A) F hrad ht ht'
  have hy : Summable y := by
    refine Summable.of_norm_bounded hsum (fun n => ?_)
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.le _)]
    gcongr
    simpa using (F^n).le_opNorm (1 : A)
  have hpos (n : ℕ) : 0 ≤ y n := smul_nonneg (pow_nonneg ht.le _)
    (positive_power_apply F hF n zero_le_one)
  refine ⟨∑' n, y n, tsum_nonneg hpos, ?_, ?_⟩
  · have htail := (F.hasSum hy.hasSum).const_smul t
    have hshift (n : ℕ) : t • F (y n) = y (n+1) := by
      dsimp only [y]
      rw [pow_succ' F, pow_succ' t, ← smul_smul, F.map_smul_of_tower]
      rfl
    have htail' : HasSum (fun n => y (n+1)) (t • F (∑' n, y n)) :=
      htail.congr_fun fun n => (hshift n).symm
    calc
      _ = y 0 + ∑' n, y (n+1) := hy.tsum_eq_zero_add
      _ = _ := by rw [htail'.tsum_eq]; simp [y]
  · have htr := tr.hasSum hy.hasSum
    have hgeom := (hasSum_geometric_of_lt_one ht.le ht').mul_left (c / 4)
    apply hasSum_le _ hgeom htr
    intro n
    change c / 4 * t ^ n ≤ tr (y n)
    have hh := htrace ((F^n) 1) (positive_power_apply F hF n zero_le_one)
    have hlow := one_le_four_norm_power F hF hr n
    have haux : c/4 ≤ tr ((F^n) (1 : A)) := by nlinarith
    simpa [y, mul_comm] using mul_le_mul_of_nonneg_left haux (pow_nonneg ht.le n)

end

/-- A positive matrix map of spectral radius one has a positive trace-one fixed point. -/
theorem exists_positive_fixed_point_of_radius_one (F : Matrix d d ℂ →L[ℂ] Matrix d d ℂ)
    (hF : ∀ T, 0 ≤ T → 0 ≤ F T) (hr : spectralRadius ℂ F = 1) :
    ∃ T : Matrix d d ℂ, 0 ≤ T ∧ T.trace.re = 1 ∧ F T = T := by
  obtain ⟨c, hc, htrace⟩ := exists_mul_norm_le_trace (d := d)
  let a (n : ℕ) := ((n : ℝ) + 2)⁻¹
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hsmall (n : ℕ) : a n < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  let tr := Complex.reCLM.comp ((Matrix.traceLinearMap d ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  choose Y hY hEq hYtr using fun n => exists_damped_orbit F hF hr tr hc htrace
    (sub_pos.mpr (hsmall n)) (sub_lt_self 1 (ha n))
  let u (n : ℕ) := (Y n).trace.re
  have hub (n : ℕ) : c/4 * (a n)⁻¹ ≤ u n := by
    change c/4 * (a n)⁻¹ ≤ tr (Y n)
    simpa only [sub_sub_cancel] using hYtr n
  have hu (n : ℕ) : 0 < u n := (mul_pos (by positivity) (inv_pos.mpr (ha n))).trans_le (hub n)
  let W (n : ℕ) := (u n)⁻¹ • Y n
  have hW (n : ℕ) : 0 ≤ W n := smul_nonneg (inv_nonneg.mpr (hu n).le) (hY n)
  have hTr (n : ℕ) : (W n).trace.re = 1 := by
    simp [W, Matrix.trace_smul, u, (hu n).ne']
  have hnorm (n : ℕ) : W n ∈ Metric.closedBall 0 c⁻¹ := by
    rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hc, mul_comm]
    exact (htrace _ (hW n)).trans_eq (hTr n)
  have hinv (n : ℕ) : (u n)⁻¹ ≤ (4/c) * a n := by
    have hh := (inv_anti₀ (mul_pos (by positivity : 0 < c/4) (inv_pos.mpr (ha n))) (hub n))
    simpa [mul_inv_rev, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have hlim : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun n => (inv_pos.mpr (hu n)).le) hinv (by simpa using ha0.const_mul (4/c))
  obtain ⟨T, _, j, hj, hjT⟩ := (isCompact_closedBall _ _).tendsto_subseq hnorm
  refine ⟨T, ge_of_tendsto' hjT (fun n => hW (j n)), ?_, ?_⟩
  · have ht := (Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.tendsto.comp hjT
    exact tendsto_nhds_unique_of_forall ht tendsto_const_nhds (fun n => hTr (j n))
  · have hfixed (n : ℕ) : W n = (u n)⁻¹ • (1 : Matrix d d ℂ) + (1-a n) • F (W n) := by
      change (u n)⁻¹ • Y n = _
      conv_lhs => rw [hEq n, smul_add]
      rw [show W n = (u n)⁻¹ • Y n from rfl, F.map_smul_of_tower]
      congr 1
      exact smul_comm _ _ _
    have hlim' := ((hlim.comp hj.tendsto_atTop).smul_const (1 : Matrix d d ℂ)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (ha0.comp hj.tendsto_atTop)).smul
        (F.continuous.continuousAt.tendsto.comp hjT))
    have he := tendsto_nhds_unique hjT (hlim'.congr (fun n => (hfixed (j n)).symm))
    simpa using he.symm

/-- The positive eigenmatrix at the positive spectral radius of a finite matrix map.
The trace is normalized to one in the complex matrix algebra. -/
theorem exists_posSemidef_eigenmatrix_of_spectralRadius (F : Matrix d d ℂ →L[ℂ] Matrix d d ℂ)
    (hF : ∀ T, 0 ≤ T → 0 ≤ F T) (hr : 0 < (spectralRadius ℂ F).toReal) :
    ∃ T : Matrix d d ℂ, T.PosSemidef ∧ T.trace = 1 ∧
      F T = ((spectralRadius ℂ F).toReal : ℂ) • T := by
  let r := (spectralRadius ℂ F).toReal
  let G := ((r⁻¹ : ℝ) : ℂ) • F
  have hr' : 0 < r := hr
  have hG (T : Matrix d d ℂ) (hT : 0 ≤ T) : 0 ≤ G T := by
    change 0 ≤ ((r⁻¹ : ℝ) : ℂ) • F T
    rw [Complex.coe_smul]
    exact smul_nonneg (inv_nonneg.mpr hr'.le) (hF _ hT)
  have he : spectrum ℂ G = ((r⁻¹ : ℝ) : ℂ) • spectrum ℂ F :=
    spectrum.smul_eq_smul _ F (spectrum.nonempty F)
  obtain ⟨x, hx, hxr⟩ := spectrum.exists_nnnorm_eq_spectralRadius F
  have hxnorm : ‖x‖ = r := by simpa [r] using congrArg ENNReal.toReal hxr
  have hxmax {z : ℂ} (hz : z ∈ spectrum ℂ F) : ‖z‖ ≤ r := by
    have hh : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ F := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le z hz le_rfl
    rw [← hxr] at hh
    exact (show ‖z‖ ≤ ‖x‖ from ENNReal.coe_le_coe.mp hh).trans_eq hxnorm
  have hrG : spectralRadius ℂ G = 1 := by
    obtain ⟨y, hy, hyr⟩ := spectrum.exists_nnnorm_eq_spectralRadius G
    have hupper : ‖y‖ ≤ 1 := by
      rw [he] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa [norm_smul, abs_of_nonneg hr'.le, hr'.ne'] using
        mul_le_mul_of_nonneg_left (hxmax hz) (inv_nonneg.mpr hr'.le)
    have hmem : ((r⁻¹ : ℝ) : ℂ) • x ∈ spectrum ℂ G := he ▸ ⟨x, hx, rfl⟩
    have hl : (‖((r⁻¹ : ℝ) : ℂ) • x‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ G := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le _ hmem le_rfl
    have hn : ‖((r⁻¹ : ℝ) : ℂ) • x‖ = 1 := by simp [abs_of_nonneg hr'.le, hxnorm, hr'.ne']
    have hn' : ‖((r⁻¹ : ℝ) : ℂ) • x‖₊ = 1 := NNReal.eq hn
    rw [hn', ENNReal.coe_one] at hl
    apply le_antisymm _ hl
    rw [← hyr, ← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact hupper
  obtain ⟨T, hT, htr, hFT⟩ := exists_positive_fixed_point_of_radius_one G hG hrG
  have hp := Matrix.nonneg_iff_posSemidef.mp hT
  refine ⟨T, hp, Complex.ext htr (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm, ?_⟩
  have heq := congrArg (fun Z : Matrix d d ℂ => (r : ℂ) • Z) hFT
  simpa [G, smul_smul, hr'.ne'] using heq

end Marcinkiewicz
