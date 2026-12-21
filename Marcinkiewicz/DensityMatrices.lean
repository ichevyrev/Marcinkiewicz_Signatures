module

public import Marcinkiewicz.PositivePowers
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The finite-dimensional space of density matrices -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Set

variable {ι : Type*} (d : Type*) [Fintype d] [DecidableEq d]

/-- Positive matrices of trace one. Positivity makes the trace real. -/
def densityMatrices : Set (Matrix d d ℂ) := {T | 0 ≤ T ∧ T.trace.re = 1}

omit [DecidableEq d] in
theorem trace_eq_one_of_mem_densityMatrices {T : Matrix d d ℂ} (hT : T ∈ densityMatrices d) :
    T.trace = 1 := Complex.ext hT.2
      (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hT.1).trace_nonneg).2.symm

theorem convex_densityMatrices : Convex ℝ (densityMatrices d) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hX.1) (smul_nonneg hb hY.1), ?_⟩
  simp [Matrix.trace_smul, hX.2, hY.2, hab]

omit [DecidableEq d] in
theorem isClosed_densityMatrices : IsClosed (densityMatrices d) := by
  have hc : Continuous (fun X : Matrix d d ℂ => X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact isClosed_Ici.inter (isClosed_eq hc continuous_const)

theorem isCompact_densityMatrices [Nonempty d] : IsCompact (densityMatrices d) := by
  obtain ⟨c, hc, h⟩ := exists_mul_norm_le_trace (d := d)
  apply (isCompact_closedBall (0 : Matrix d d ℂ) c⁻¹).of_isClosed_subset (isClosed_densityMatrices d)
  intro T hT
  rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hc, mul_comm]
  exact (h _ hT.1).trans_eq hT.2

variable {d}

/-- The vector of real expectation values against a finite-matrix state. -/
noncomputable def stateCoords (H : ι → Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℝ] (ι → ℝ) where
  toFun T i := (H i * T).trace.re
  map_add' X Y := by ext i; simp [mul_add]
  map_smul' c X := by ext i; simp [Matrix.trace_smul, Algebra.mul_smul_comm]

theorem continuous_stateCoords (H : ι → Matrix d d ℂ) : Continuous (stateCoords H) := by
  apply continuous_pi
  intro i
  exact Complex.continuous_re.comp (continuous_const.mul continuous_id).matrix_trace

end Marcinkiewicz.FiniteCutoff
