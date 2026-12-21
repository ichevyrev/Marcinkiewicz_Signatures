module

public import Marcinkiewicz.CollectiveSpectrumBounds
public import Marcinkiewicz.WeightedNonnormalLimit

/-! # The finite collective spectral limit

The compact set of one-site density matrices supplies the classical state
space. Vanishing perturbations may be nonnormal and may vary along an
arbitrary sequence of increasing tensor powers.
-/

public section

namespace Marcinkiewicz.FiniteCutoff

open Filter MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Nonempty d]

/-- The perturbed spectral abscissa converges to the largest one-site real symbol
value. The averaged tensor density supplies the commuting full-support trace,
including along any subsequence of tensor sizes tending to infinity. -/
theorem tendsto_spectralAbscissa_collective_subseq (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ)
    (α : ℂ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (E : ∀ j, Matrix (Sites d (t j)) (Sites d (t j)) ℂ)
    (hE : Tendsto (fun j => ‖E j‖) atTop (𝓝 0)) (hcE : ∀ j, Commute (meanTensorDensity ν (t j)) (E j)) :
    Tendsto (fun j => sSup (Complex.re '' spectrum ℂ (α • symmetrisedMatrixPolynomial
      (fun i => collectiveMean (H i) (t j)) p + E j))) atTop
      (𝓝 (sSup (range fun T : densityMatrices d => α.re * MvPolynomial.eval (stateCoords H T.val) p))) := by
  let : CompactSpace (densityMatrices d) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices d)
  let : Nonempty (densityMatrices d) := by
    obtain ⟨T, hT, -⟩ := exists_density_of_eigenvalue (Matrix.isHermitian_zero (n := d) (α := ℂ)) (Classical.arbitrary d)
    exact ⟨⟨T, hT⟩⟩
  by_cases hα : α = 0
  · subst α
    simpa using tendsto_spectralAbscissa_of_norm_zero E hE
  let Q j := symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) (t j)) p
  let W j := meanTensorDensity ν (t j)
  let f (T : densityMatrices d) := MvPolynomial.eval (stateCoords H T.val) p
  obtain ⟨R, hR⟩ := exists_eventually_norm_collectivePolynomial_le H hH p
  apply tendsto_spectralAbscissa_weighted_of_compact_fullSupport (μ := ν) (f := f) Q E W
    (fun j => meanTensorDensity_mem ν (t j)) (fun j => meanTensorDensity_commute_collectivePolynomial ν hν H p (t j))
    hcE α hα (fun j => isHermitian_symmetrisedMatrixPolynomial _ (fun i => isHermitian_collectiveMean (hH i) (t j)) p)
    (ht.eventually hR) hE
  · exact p.continuous_eval.comp ((continuous_stateCoords H).comp continuous_subtype_val)
  · intro k
    exact (tendsto_meanTensorDensity_polynomial_pow ν H hH p k).comp ht
  · intro b hb
    exact ht.eventually (eventually_real_smul_collectivePolynomial_le H hH p α.re hb)

end Marcinkiewicz.FiniteCutoff
