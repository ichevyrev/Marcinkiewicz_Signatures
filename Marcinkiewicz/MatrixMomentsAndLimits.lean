module

public import Marcinkiewicz.Antipode
public import Marcinkiewicz.ConjugationExpectation
public import Marcinkiewicz.CollectiveLimit
public import Marcinkiewicz.SpectralTransmission

/-! # Matrix moments and collective limits

These statements collect the conclusions of Lemmas 2, 6, 7 and Proposition 8
in the notation of the manuscript. The individual estimates remain available
with their own, often weaker, hypotheses.
-/

public section

namespace Marcinkiewicz

open MeasureTheory Filter Set Topology
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι d : Type*} [Fintype d] [DecidableEq d]

/-- Lemma 2. For each fixed evaluation the word series converges absolutely
almost surely. Its sum lies in L², has the stated first and second moments,
and is unitary almost surely when the generators are skew-Hermitian. -/
theorem first_and_second_moments
    {V Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] Matrix d d ℂ) :
    let a := fun i => N (b i)
    let Y := fun ω => ∑' w : List ι, X ω w • (w.map a).prod
    (∀ᵐ ω ∂μ, Summable (fun w : List ι => ‖X ω w • (w.map a).prod‖)) ∧
    MemLp Y 2 μ ∧ (∫ ω, Y ω ∂μ) = NormedSpace.exp (TensorAlgebra.lift ℝ N A) ∧
    (∀ T : Matrix d d ℂ, Integrable (fun ω => Y ω * T * (Y ω).conjTranspose) μ ∧
      (∫ ω, Y ω * T * (Y ω).conjTranspose ∂μ) =
        (NormedSpace.exp (LinearMap.toContinuousLinearMap (tensorMatrixAction N A))) T) ∧
    ((∀ v, (N v).conjTranspose = -N v) → ∀ᵐ ω ∂μ, Y ω ∈ unitary (Matrix d d ℂ)) := by
  intro a Y
  obtain ⟨hs, hl, _⟩ := random_word_evaluation b A X hg hi he a
  exact ⟨hs, hl, integral_word_evaluation_eq_exp b A X hg hi he N,
    integral_conjugation_eq_exp b A X hg hi he N,
    fun h => ae_unitary_word_evaluation b A X hg hi he a (fun i => h (b i))⟩

namespace FiniteCutoff

variable [Nonempty d]

private theorem stateBody_nonempty (H : ι → Matrix d d ℂ) :
    (stateCoords H '' densityMatrices d).Nonempty := by
  obtain ⟨T, ht, _⟩ := exists_density_of_eigenvalue
    (Matrix.isHermitian_zero (n := d) (α := ℂ)) (Classical.arbitrary d)
  exact ⟨_, T, ht, rfl⟩

/-- Lemma 6. The maximum eigenvalue and the operator norm of the Hermitian
polynomial have the respective classical upper bounds in the limit superior. -/
theorem collectivePolynomial_upper_bounds [Fintype ι] (H : ι → Matrix d d ℂ)
    (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ) :
    let K := stateCoords H '' densityMatrices d
    let f := fun x => MvPolynomial.eval x p
    let Q := fun n => symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p
    ∃ x ∈ K, ∃ y ∈ K, IsMaxOn f K x ∧ IsMaxOn (fun z => |f z|) K y ∧
      limsup (fun n => sSup (Complex.re '' spectrum ℂ (Q n))) atTop ≤ f x ∧
      limsup (fun n => ‖Q n‖) atTop ≤ |f y| := by
  intro K f Q
  have hc : IsCompact K := (isCompact_densityMatrices d).image (continuous_stateCoords H)
  have hf : Continuous f := p.continuous_eval
  obtain ⟨x, hx, hmx⟩ := hc.exists_isMaxOn (stateBody_nonempty H) hf.continuousOn
  obtain ⟨y, hy, hmy⟩ := hc.exists_isMaxOn (stateBody_nonempty H) hf.abs.continuousOn
  have hnorm (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ‖Q n‖ ≤ |f y| + ε :=
    eventually_norm_collectivePolynomial_le H hH p (fun T hT => hmy ⟨T, hT, rfl⟩) hε
  refine ⟨x, hx, y, hy, hmx, hmy, ?_, ?_⟩
  · have hlo : ∀ᶠ n in atTop, -(|f y| + 1) ≤ sSup (Complex.re '' spectrum ℂ (Q n)) := by
      filter_upwards [hnorm 1 zero_lt_one] with n hn
      obtain ⟨z, hz, he⟩ := (isGreatest_sSup_matrix_spectrum (Q n) Complex.continuous_re).1
      rw [← he]
      exact (abs_le.mp ((Complex.abs_re_le_norm z).trans ((spectrum.norm_le_norm_of_mem hz).trans hn))).1
    apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hlo)
    filter_upwards [eventually_collectivePolynomial_le H hH p (M := f x)
      (fun T hT => hmx ⟨T, hT, rfl⟩) hε] with n hn
    have hh : (Q n).IsHermitian :=
      isHermitian_symmetrisedMatrixPolynomial _ (fun i => isHermitian_collectiveMean (hH i) n) p
    simpa only [sub_self, norm_zero, add_zero] using spectralAbscissa_le_of_approx (B := Q n) hh hn
  · exact le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n => norm_nonneg (Q n))) (hnorm ε hε)

/-- Lemma 7. The same mixture commutes with every collective generator and
captures every polynomial moment, including the zeroth moment. -/
theorem moments_of_mixture (ν : Measure (densityMatrices d)) [IsProbabilityMeasure ν]
    (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) :
    (∀ n (Z : Matrix d d ℂ), Commute (meanTensorDensity ν n) (collectiveLie d n Z)) ∧
    ∀ (p : MvPolynomial ι ℝ) (k : ℕ),
      Tendsto (fun n => (((symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p)^k) *
        meanTensorDensity ν n).trace) atTop
        (𝓝 ((∫ T : densityMatrices d, (MvPolynomial.eval (stateCoords H T.val) p)^k ∂ν : ℝ) : ℂ)) :=
  ⟨meanTensorDensity_commute_collective ν hν, tendsto_meanTensorDensity_polynomial_pow ν H hH⟩

/-- Proposition 8 with an attained maximum, for every sequence of tensor sizes
tending to infinity. Taking t to be the identity gives the full sequence. -/
theorem collective_spectral_limit [Fintype ι] (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ)
    (α : ℂ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (E : ∀ j, Matrix (Sites d (t j)) (Sites d (t j)) ℂ)
    (hE : Tendsto (fun j => ‖E j‖) atTop (𝓝 0)) (hcE : ∀ j, Commute (meanTensorDensity ν (t j)) (E j)) :
    let K := stateCoords H '' densityMatrices d
    let f := fun x => α.re * MvPolynomial.eval x p
    ∃ x ∈ K, IsMaxOn f K x ∧
      Tendsto (fun j => sSup (Complex.re '' spectrum ℂ (α • symmetrisedMatrixPolynomial
        (fun i => collectiveMean (H i) (t j)) p + E j))) atTop (𝓝 (f x)) := by
  intro K f
  have hc : IsCompact K := (isCompact_densityMatrices d).image (continuous_stateCoords H)
  have hf : Continuous f := continuous_const.mul p.continuous_eval
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn (stateBody_nonempty H) hf.continuousOn
  refine ⟨x, hx, hm, ?_⟩
  have hmax : IsGreatest (range fun T : densityMatrices d => f (stateCoords H T.val)) (f x) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨T, hT, rfl⟩ := hx
      exact ⟨⟨T, hT⟩, rfl⟩
    · rintro _ ⟨T, rfl⟩
      exact hm ⟨T, T.property, rfl⟩
  rw [← hmax.csSup_eq]
  exact tendsto_spectralAbscissa_collective_subseq ν hν H hH p α t ht E hE hcE

end FiniteCutoff
end Marcinkiewicz
