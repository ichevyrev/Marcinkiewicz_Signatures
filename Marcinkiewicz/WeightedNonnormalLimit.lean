module

public import Marcinkiewicz.CommutingTrace
public import Marcinkiewicz.ProductStateMoments
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Spectral endpoints tested by commuting density matrices -/

public section

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Marcinkiewicz

/-- A trace-one positive matrix defines a contractive functional in operator norm. -/
theorem norm_trace_mul_density_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {W : Matrix d d ℂ} (hW : W ∈ FiniteCutoff.densityMatrices d) (X : Matrix d d ℂ) :
    ‖(X*W).trace‖ ≤ ‖X‖ := by
  let F := FiniteCutoff.traceState W hW.1
  have h1 : F 1 = 1 := by
    change (1*W).trace = 1
    rw [one_mul, FiniteCutoff.trace_eq_one_of_mem_densityMatrices d hW]
  have hcs := PositiveLinearMap.norm_map_star_mul_le F 1 X
  simp only [star_one, one_mul, h1, norm_one, Real.sqrt_one] at hcs
  have hh := F.norm_apply_le_of_nonneg _ (star_mul_self_nonneg X)
  rw [h1, norm_one, one_mul, CStarRing.norm_star_mul_self] at hh
  exact hcs.trans ((Real.sqrt_le_sqrt hh).trans_eq (by rw [← sq, Real.sqrt_sq (norm_nonneg _)]))

/-- The nonnormal endpoint limit holds when the trace moments are tested
against positive, normalized densities commuting with both the leading
Hermitian part and the error. -/
theorem tendsto_spectralAbscissa_weighted_of_compact_fullSupport
    {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    (Q E W : ∀ n, Matrix (D n) (D n) ℂ)
    (hW : ∀ n, W n ∈ FiniteCutoff.densityMatrices (D n))
    (hcQ : ∀ n, Commute (W n) (Q n)) (hcE : ∀ n, Commute (W n) (E n))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [BorelSpace Ω] [μ.IsOpenPosMeasure]
    (α : ℂ) (hα : α ≠ 0) (hherm : ∀ n, (Q n).IsHermitian)
    {R : ℝ} (hQ : ∀ᶠ n in atTop, ‖Q n‖ ≤ R) (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hf : Continuous f)
    (hm : ∀ k : ℕ, Tendsto (fun n => (((Q n)^k) * W n).trace) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ)))
    (hupper : ∀ b > sSup (range fun x => α.re * f x),
      ∀ᶠ n in atTop, α.re • Q n ≤ b • (1 : Matrix (D n) (D n) ℂ)) :
    Tendsto (fun n => sSup (Complex.re '' spectrum ℂ (α • Q n + E n))) atTop
      (𝓝 (sSup (range fun x => α.re * f x))) := by
  obtain ⟨K, hK⟩ := (isCompact_range hf.abs).bddAbove
  have hS : 0 ≤ max R K := (abs_nonneg _).trans ((hK (mem_range_self (Classical.arbitrary Ω))).trans (le_max_right R K))
  have hQR := hQ.mono fun _ hn => hn.trans (le_max_left R K)
  have hfR : ∀ᵐ x ∂μ, |f x| ≤ max R K :=
    Eventually.of_forall fun x => (hK (mem_range_self x)).trans (le_max_right R K)
  apply tendsto_spectralAbscissa_of_lower_witnesses Q E α hherm hE _ hupper
  intro l hl
  obtain ⟨b, hlb, hb⟩ := exists_between hl
  have hc : Continuous (fun x => α.re * f x) := continuous_const.mul hf
  obtain ⟨x, hx⟩ := (isCompact_range hc).sSup_mem (range_nonempty _)
  have hopen := (isOpen_Ioi.preimage hc).measure_pos μ
    (show ((fun x => α.re * f x) ⁻¹' Ioi b).Nonempty from ⟨x, hb.trans_eq hx.symm⟩)
  have hmass : 0 < μ.real {x | b ≤ α.re * f x} :=
    ENNReal.toReal_pos (hopen.trans_le (measure_mono (fun _ hz => le_of_lt hz))).ne' (measure_ne_top μ _)
  apply eventually_exists_re_gt_of_affine_norm_detection Q E α hα hherm hS hQR hE hfR _ hlb hmass
  intro s a c hnonneg ha hac hcMass
  let β := (α.re : ℂ)/α
  let A (n : ℕ) := (s : ℂ) • (1 : Matrix (D n) (D n) ℂ) + β • (α • Q n + E n)
  let L (n : ℕ) := (FiniteCutoff.traceState (W n) (hW n).1).toLinearMap.restrictScalars ℝ
  have hL (n : ℕ) (X : Matrix (D n) (D n) ℂ) : ‖L n X‖ ≤ ‖X‖ := by
    change ‖FiniteCutoff.traceState (W n) (hW n).1 X‖ ≤ ‖X‖
    rw [FiniteCutoff.traceState_apply]
    exact norm_trace_mul_density_le (hW n) X
  have hi (k : ℕ) : Integrable (fun x => f x ^ k) μ :=
    Integrable.of_bound (hf.pow k).aestronglyMeasurable ((max R K)^k) <| hfR.mono fun x hx => by
      simpa only [norm_pow, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx k
  have hm' := affine_linearMap_moments Q E L hL α β α.re s (div_mul_cancel₀ _ hα) hQR hE hi (by
    intro k
    simpa only [L, LinearMap.restrictScalars_apply, PositiveLinearMap.coe_toLinearMap,
      FiniteCutoff.traceState_apply] using hm k)
  obtain ⟨k, hk⟩ := exists_lt_integral_pow
    (measurable_const.add (measurable_const.mul hf.measurable)) hnonneg (fun k => (hm' k).1) ha hac hcMass
  have hh : a ^ k < ‖((∫ x, (s+α.re*f x)^k ∂μ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hk.trans_le (le_abs_self _)
  filter_upwards [((hm' k).2.norm.eventually_const_lt hh)] with n hlarge
  by_contra! h
  have hcomm : Commute (W n) (A n) :=
    ((Commute.one_right _).smul_right (s : ℂ)).add_right (((hcQ n).smul_right α).add_right (hcE n) |>.smul_right β)
  apply hlarge.not_ge
  change ‖FiniteCutoff.traceState (W n) (hW n).1 ((A n)^k)‖ ≤ a^k
  rw [FiniteCutoff.traceState_apply]
  apply norm_trace_mul_le_of_commuting_density (hW n) (hcomm.pow_right k)
  rw [spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _) k]
  rintro _ ⟨z, hz, rfl⟩
  exact (norm_pow z k).le.trans (pow_le_pow_left₀ (norm_nonneg z) (h z hz) k)

end Marcinkiewicz
