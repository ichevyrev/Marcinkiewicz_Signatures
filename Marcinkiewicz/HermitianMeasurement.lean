module

public import Marcinkiewicz.CutoffMeasurement
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Module

/-! # Measuring a finite family of Hermitian matrices

For each observable H take the two positive effects ‖H‖ I ± H. A further
identity effect makes the normalizing constant positive for every tuple.
Their signed difference recovers the original observable.
-/

public section

namespace Marcinkiewicz.FiniteCutoff

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

/-- A single finite measurement gives unbiased real coordinate estimators
for every Hermitian tuple, without a commutativity assumption. -/
theorem exists_measurement_of_hermitian {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) :
    ∃ (E : Measurement (Option (ι × Bool)) d) (z : Option (ι × Bool) → ι → ℝ),
      ∀ i, E.integrate (fun u => z u i) = H i := by
  classical
  let R := 1 + ∑ i, (2 * ‖H i‖)
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (norm_nonneg _))
  let raw : Option (ι × Bool) → Matrix d d ℂ
    | none => 1
    | some (i, true) => ‖H i‖ • 1 + H i
    | some (i, false) => ‖H i‖ • 1 - H i
  have hpos (u) : 0 ≤ raw u := by
    rcases u with _ | ⟨i, b⟩
    · exact Matrix.PosSemidef.one.nonneg
    cases b
    · apply sub_nonneg.mpr
      simpa only [← Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self (H i) (hH i)
    · change 0 ≤ ‖H i‖ • 1 + H i
      rw [add_comm]
      apply neg_le_iff_add_nonneg.mp
      simpa only [← Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.neg_algebraMap_norm_le_self (H i) (hH i)
  have hsum : ∑ u, raw u = R • 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, raw]
    have hpair (i : ι) : ‖H i‖ • (1 : Matrix d d ℂ) + H i + (‖H i‖ • 1 - H i) =
        (2 * ‖H i‖) • 1 := by module
    simp only [hpair, R, add_smul, one_smul, Finset.sum_smul]
  let E : Measurement (Option (ι × Bool)) d :=
    ⟨fun u => R⁻¹ • raw u, fun u => smul_nonneg (inv_nonneg.mpr hR.le) (hpos u),
     by rw [← Finset.smul_sum, hsum, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]⟩
  let z : Option (ι × Bool) → ι → ℝ
    | none, _ => 0
    | some (j, b), i => if j = i then (if b then R/2 else -R/2) else 0
  refine ⟨E, z, fun i => ?_⟩
  rw [Measurement.integrate, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, z, E, raw, zero_smul, zero_add]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, Bool.false_eq_true, ite_false, smul_smul]
    have hplus : R / 2 * R⁻¹ = 1/2 := by field_simp
    have hminus : -R / 2 * R⁻¹ = -(1/2) := by field_simp
    rw [hplus, hminus]
    module
  · intro j _ hj
    simp [hj]
  · simp

end Marcinkiewicz.FiniteCutoff
