module

public import Marcinkiewicz.SymmetricBody
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Interior of the joint expectation body of independent observables -/

public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator Topology
open Matrix Set Filter

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Nonempty d]

/-- Linear independence bounds the coefficient norm by a constant times the
operator norm of each linear combination. The dual body thus contains a ball. -/
theorem stateCoords_image_mem_nhds_zero (H : ι → Matrix d d ℂ)
    (hi : LinearIndependent ℝ H) (hh : ∀ i, (H i).IsHermitian)
    (ht : ∀ i, (H i).transpose = -H i) :
    stateCoords H '' densityMatrices d ∈ 𝓝 0 := by
  classical
  obtain ⟨K, _, hK⟩ := (Fintype.linearCombination ℝ H).injective_iff_antilipschitz.mp
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hi)
  let C : ℝ := Fintype.card ι * (K : ℝ)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  apply Metric.mem_nhds_iff.mpr
  refine ⟨(C+1)⁻¹, inv_pos.mpr (by linarith), ?_⟩
  intro x hx
  have hx' : ‖x‖ < (C+1)⁻¹ := by simpa [Metric.mem_ball] using hx
  have hcx : C * ‖x‖ ≤ 1 := by
    have := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp (by simpa only [one_div] using hx' : ‖x‖ < 1 / (C+1))
    nlinarith [norm_nonneg x]
  apply (mem_stateCoords_image_iff_norm H hh ht x).mpr
  intro a
  have ha : ‖a‖ ≤ (K : ℝ) * ‖∑ i, a i • H i‖ := by
    simpa [Fintype.linearCombination_apply] using hK.le_mul_dist a 0
  calc
    |∑ i, a i * x i| ≤ ∑ i, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖a‖ * ‖x‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm x i) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * (‖a‖ * ‖x‖) := by simp
    _ ≤ (Fintype.card ι : ℝ) * (((K : ℝ) * ‖∑ i, a i • H i‖) * ‖x‖) := by gcongr
    _ = (C * ‖x‖) * ‖∑ i, a i • H i‖ := by dsimp [C]; ring
    _ ≤ 1 * ‖∑ i, a i • H i‖ := by gcongr
    _ = _ := one_mul _

/-- A skew-transpose Hermitian tuple has a symmetric state body. If the body
contains a neighbourhood of zero, no nonzero linear relation can hold. -/
theorem symmetric_independent_of_interior
    (Y : ι → Matrix d d ℂ) (hh : ∀ i, (Y i).IsHermitian) (ht : ∀ i, (Y i).transpose = -Y i)
    (h0 : stateCoords Y '' densityMatrices d ∈ 𝓝 0) :
    (∀ x ∈ stateCoords Y '' densityMatrices d, -x ∈ stateCoords Y '' densityMatrices d) ∧
    LinearIndependent ℝ Y := by
  classical
  have hc := mem_stateCoords_image_iff_norm Y hh ht
  constructor
  · intro x hx
    apply (hc _).2
    intro a
    simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg] using (hc x).1 hx a
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    let x := fun j : ι => if j = i then (1:ℝ) else 0
    have hcont : Continuous (fun t : ℝ => fun j => t * x j) := by fun_prop
    have hlim : Tendsto (fun t : ℝ => fun j => t * x j) (𝓝[>] 0) (𝓝 0) := by
      change Tendsto _ _ (𝓝 (fun _ : ι => (0 : ℝ)))
      simpa using (hcont.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht', hmem⟩ := (hr.and (hlim h0)).exists
    have bound := (hc _).1 hmem a
    rw [ha, norm_zero, abs_nonpos_iff] at bound
    have hz : a i * t = 0 := by simpa [x] using bound
    exact (mul_eq_zero.mp hz).resolve_right ht'.ne'

end Marcinkiewicz.FiniteCutoff
