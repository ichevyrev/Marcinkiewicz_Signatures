module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Instances.Matrix

/-! # Bounds for powers of positive matrix maps

An order-preserving map is bounded in terms of its value on the identity.
On the positive cone of a finite matrix algebra, the real trace controls the
operator norm. Both bounds also hold for each power of a positive map.
-/

public section

namespace Marcinkiewicz

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
open Filter Topology

/-- Four positive parts suffice to bound a complex linear positive map on
the entire algebra in terms of its value at the identity. -/
theorem norm_positive_map_apply_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (F : A →ₚ[ℂ] A) (x : A) : ‖F x‖ ≤ 4 * ‖F 1‖ * ‖x‖ := by
  obtain ⟨y, hy, hnorm, hsum⟩ := CStarAlgebra.exists_sum_four_nonneg x
  calc
    ‖F x‖ = ‖∑ i : Fin 4, Complex.I ^ (i : ℕ) • F (y i)‖ := by
      conv_lhs => rw [hsum, map_sum]; simp only [map_smul]
    _ ≤ ∑ i : Fin 4, ‖Complex.I ^ (i : ℕ) • F (y i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖F 1‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact (F.norm_apply_le_of_nonneg _ (hy i)).trans
        (mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _))
    _ = _ := by simp; ring

/-- The trace is uniformly strictly positive on the compact set of positive
matrices of operator norm one. -/
theorem exists_mul_norm_le_trace {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    ∃ c : ℝ, 0 < c ∧ ∀ T : Matrix d d ℂ, 0 ≤ T → c * ‖T‖ ≤ T.trace.re := by
  let K := Metric.sphere (0 : Matrix d d ℂ) 1 ∩ Set.Ici 0
  have hc : IsCompact K := (isCompact_sphere _ _).inter_right isClosed_Ici
  have h1 : (1 : Matrix d d ℂ) ∈ K := ⟨by simp, Matrix.PosSemidef.one.nonneg⟩
  have ht : Continuous (fun X : Matrix d d ℂ => X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  obtain ⟨W, hW, hmin⟩ := hc.exists_isMinOn ⟨1, h1⟩ ht.continuousOn
  have hw : ‖W‖ = 1 := by simpa using hW.1
  have hp := Matrix.nonneg_iff_posSemidef.mp (show 0 ≤ W from hW.2)
  have htpos : 0 < W.trace.re := by
    have hne : W.trace ≠ 0 := fun h => by simp [hp.trace_eq_zero_iff.mp h] at hw
    have h := Complex.nonneg_iff.mp hp.trace_nonneg
    exact h.1.lt_of_ne' (fun hr => hne (Complex.ext hr h.2.symm))
  refine ⟨W.trace.re, htpos, fun T hT => ?_⟩
  by_cases hz : T = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hU : ‖T‖⁻¹ • T ∈ K := ⟨by simp [norm_smul, hn.ne'], smul_nonneg (by positivity) hT⟩
  have hu := hmin hU
  change W.trace.re ≤ (‖T‖⁻¹ • T).trace.re at hu
  simpa [Matrix.trace_smul, ← div_eq_inv_mul, le_div_iff₀ hn] using hu

/-- Gelfand's formula gives absolute convergence inside the spectral radius
of convergence of the power series, even when the operator norm is larger. -/
theorem summable_damped_norm_powers {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) (ha : spectralRadius ℂ a ≤ 1) {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) : Summable (fun n : ℕ => t ^ n * ‖a ^ n‖) := by
  obtain ⟨q, hq, hqt⟩ := exists_between (one_lt_inv_iff₀.mpr ⟨ht, ht'⟩)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have htq : t * q < 1 := by simpa [mul_comm] using ((lt_div_iff₀ ht).mp (by simpa using hqt : q < 1/t))
  have hq' : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_lt_ofReal_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr hq
  have h := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const (ha.trans_lt hq')
  apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (mul_nonneg ht.le hq0.le) htq)
  filter_upwards [h, eventually_ne_atTop 0] with n hn hn0
  have hroot := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).mp hn
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hroot.le n
  rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn0] at hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (norm_nonneg _)), mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg ht.le _)

end Marcinkiewicz
