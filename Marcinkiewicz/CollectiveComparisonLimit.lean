module

public import Marcinkiewicz.CollectiveLimit
public import Marcinkiewicz.CollectiveHomogeneous
public import Marcinkiewicz.SpectralTransmission

/-! # The angular symbol comparison for collective tensor evaluations -/

public section

namespace Marcinkiewicz.FiniteCutoff

open Filter Set Topology Matrix MvPolynomial MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ V Ω d : Type*} [Fintype κ] [Fintype d] [DecidableEq d] [Nonempty d]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At each angle, the probability hypotheses give the finite matrix comparison.
Invariant tensor-product densities detect the left endpoint along the same
subsequence on which the trace-dual symbol is approximated. -/
theorem symbol_at_angle_of_collective_approximations
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ))
    (N : V →ₗ[ℝ] Matrix d d ℂ) (Y : κ → Matrix d d ℂ) (hh : ∀ i, (Y i).IsHermitian)
    (q : MvPolynomial κ ℝ) (w : κ → ℕ) (m D : ℕ) (θ : ℝ)
    (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (s : ℕ → ℂ) :
    let u := Complex.exp (θ * Complex.I)
    let α := Complex.I^m * u^D
    let g := fun j => collectiveTuple N (ν j) (s j)
    let Q := fun j => symmetrisedMatrixPolynomial (fun i => collectiveMean (Y i) (ν j)) q
    Tendsto (fun j => ‖r j • TensorAlgebra.lift ℝ (g j) A - α • Q j‖) atTop (𝓝 0) →
    Tendsto (fun j => ‖r j • traceDualOne (tensorMatrixAction (g j) A) -
      symmetrisedMatrixPolynomial (fun i => phaseCoefficient u (w i) • collectiveMean (Y i) (ν j)) q‖)
      atTop (𝓝 0) →
    ∀ x ∈ stateCoords Y '' densityMatrices d, ∃ y ∈ stateCoords Y '' densityMatrices d,
      2 * symbolPhase m D θ * eval x q ≤ eval (fun i => -2 * Real.sin (w i * θ) * y i) q := by
  intro u α g Q hb hu
  let B j := TensorAlgebra.lift ℝ (g j) A
  let E j := r j • B j - α • Q j
  obtain ⟨law, hprob, hopen, hinv⟩ := exists_invariant_density_law (d := d)
  have hc (j) : Commute (meanTensorDensity law (ν j)) (E j) :=
    ((meanTensorDensity_commute_lift_collectiveTuple law hinv N (ν j) (s j) A).smul_right (r j)).sub_right
      ((meanTensorDensity_commute_collectivePolynomial law hinv Y q (ν j)).smul_right α)
  have hl := tendsto_spectralAbscissa_collective_subseq law hinv Y hh q α ν hν E hb hc
  apply principal_symbol_at_angle_of_limits Y hh q w m D θ ν hν r hr B (fun j => traceDualOne (tensorMatrixAction (g j) A)) _ _ hu
  · intro j
    have h := spectral_inequalities b A X hg hi he (g j)
    exact h.2.1.trans h.2.2
  · exact hl.congr fun j => by
      change sSup (Complex.re '' spectrum ℂ (α • Q j + (r j • B j - α • Q j))) = _
      rw [add_sub_cancel]

end Marcinkiewicz.FiniteCutoff
