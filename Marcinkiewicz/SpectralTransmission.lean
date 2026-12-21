module

public import Marcinkiewicz.SpectralInequality
public import Marcinkiewicz.NonnormalLimit
public import Marcinkiewicz.CollectiveTraceSymbol
public import Marcinkiewicz.DegreeExclusion

/-! # Passage from the exact matrix inequality to the leading polynomial -/

public section

namespace Marcinkiewicz.FiniteCutoff

attribute [local instance] LieRing.ofAssociativeRing

open Filter Set Topology Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Pointwise

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Nonempty d]

/-- Positive scalar normalization multiplies the spectral abscissa by that scalar. -/
theorem spectralAbscissa_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (B : Matrix d d ℂ) :
    sSup (Complex.re '' spectrum ℂ (r • B)) = r * sSup (Complex.re '' spectrum ℂ B) := by
  let S := Complex.re '' spectrum ℂ B
  have he : Complex.re '' spectrum ℂ (r • B) = (fun t => r*t) '' S := by
    rw [← Complex.coe_smul, spectrum.smul_eq_smul _ _ (spectrum.nonempty B)]
    ext t
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.re, ⟨z, hz, rfl⟩, by simp [smul_eq_mul]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(r:ℂ)*z, ⟨z, hz, rfl⟩, by simp⟩
  rw [he]
  have hg := isGreatest_sSup_matrix_spectrum B Complex.continuous_re
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, hg.1, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact mul_le_mul_of_nonneg_left (hg.2 hb) hr

theorem spectralAbscissa_le_of_approx {B Q : Matrix d d ℂ} (hQ : Q.IsHermitian) {b : ℝ}
    (hb : Q ≤ b • 1) : sSup (Complex.re '' spectrum ℂ B) ≤ b + ‖B-Q‖ := by
  obtain ⟨z, hz, he⟩ := (isGreatest_sSup_matrix_spectrum B Complex.continuous_re).1
  have hz' : z ∈ spectrum ℂ ((1:ℂ) • Q + (B-Q)) := by simpa using hz
  obtain ⟨t, _, herr, ht⟩ := exists_rayleigh_of_mem_spectrum hQ 1 hz'
  have h := (Complex.re_le_norm _).trans herr
  simp only [one_mul, Complex.sub_re, Complex.ofReal_re] at h
  have htb := ht 1 b (by simpa using hb)
  linarith

omit [Nonempty d] in
private theorem collectiveMean_real_smul (t : ℝ) (H : Matrix d d ℂ) (n : ℕ) :
    collectiveMean (t • H) n = t • collectiveMean H n := by
  change (n:ℝ)⁻¹ • (collectiveLie d n).toLinearMap.restrictScalars ℝ (t • H) = _
  rw [map_smul, smul_comm]
  rfl

/-- An asymptotic upper bound for a perturbed quantisation, uniform in the
matrix dimension, in terms of an actual maximizer of the one-site symbol. -/
theorem eventually_spectralAbscissa_le_scaled_symbol
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) (c : ι → ℝ)
    (q : MvPolynomial ι ℝ) (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop)
    (B : (j : ℕ) → Matrix (Sites d (ν j)) (Sites d (ν j)) ℂ)
    (hB : Tendsto (fun j => ‖B j - symmetrisedMatrixPolynomial
      (fun i => c i • collectiveMean (H i) (ν j)) q‖) atTop (𝓝 0)) :
    ∃ T ∈ densityMatrices d, ∀ ε > (0:ℝ), ∀ᶠ j in atTop,
      sSup (Complex.re '' spectrum ℂ (B j)) ≤ eval (fun i => c i * stateCoords H T i) q + ε := by
  let H' := fun i => c i • H i
  have hh (i : ι) : (H' i).IsHermitian := (hH i).smul (IsSelfAdjoint.all _)
  let f (T : Matrix d d ℂ) := eval (stateCoords H' T) q
  have hf : Continuous f := q.continuous_eval.comp (continuous_stateCoords _)
  obtain ⟨T₀, hT₀, _⟩ := exists_density_of_eigenvalue (Matrix.isHermitian_zero (n := d) (α := ℂ)) (Classical.arbitrary d)
  obtain ⟨T, hT, hmax⟩ := (isCompact_densityMatrices d).exists_isMaxOn ⟨T₀,hT₀⟩ hf.continuousOn
  have hval : f T = eval (fun i => c i * stateCoords H T i) q := by
    dsimp only [f]
    apply congrArg (fun z => eval z q)
    funext i
    simp [stateCoords, H', Matrix.trace_smul]
  refine ⟨T, hT, fun ε hε => ?_⟩
  have hu := hν (eventually_collectivePolynomial_le H' hh q (fun T' hT' => hmax hT') (half_pos hε))
  filter_upwards [hu, hB.eventually_lt_const (half_pos hε)] with j hj herr
  let Q := symmetrisedMatrixPolynomial (fun i => collectiveMean (H' i) (ν j)) q
  have hhQ : Q.IsHermitian := isHermitian_symmetrisedMatrixPolynomial _ (fun i => isHermitian_collectiveMean (hh i) _) q
  have hb := spectralAbscissa_le_of_approx (B := B j) hhQ hj
  change _ ≤ f T + ε / 2 + ‖B j - Q‖ at hb
  have hQ : Q = symmetrisedMatrixPolynomial (fun i => c i • collectiveMean (H i) (ν j)) q := by
    simp [Q, H', collectiveMean_real_smul]
  rw [hQ, hval] at hb
  linarith

theorem re_phase_eq_symbolPhase (m D : ℕ) (θ : ℝ) :
    (Complex.I ^ m * Complex.exp (θ * Complex.I)^D).re = symbolPhase m D θ := by
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The two normalized matrix estimates, a limit for the spectral abscissa on
the left and an operator-norm approximation on the right, imply the real
pointwise comparison for this angle. -/
theorem principal_symbol_at_angle_of_limits (H : ι → Matrix d d ℂ) (hh : ∀ i, (H i).IsHermitian)
    (q : MvPolynomial ι ℝ) (w : ι → ℕ) (m D : ℕ) (θ : ℝ)
    (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (B U : (j : ℕ) → Matrix (Sites d (ν j)) (Sites d (ν j)) ℂ)
    (hBU : ∀ j, 2 * sSup (Complex.re '' spectrum ℂ (B j)) ≤ sSup (Complex.re '' spectrum ℂ (U j)))
    (hB : Tendsto (fun j => sSup (Complex.re '' spectrum ℂ (r j • B j))) atTop
      (𝓝 (sSup (range (fun T : densityMatrices d =>
        (Complex.I^m * Complex.exp (θ * Complex.I)^D).re * eval (stateCoords H T.val) q)))))
    (hU : Tendsto (fun j => ‖r j • U j - symmetrisedMatrixPolynomial
      (fun i => phaseCoefficient (Complex.exp (θ * Complex.I)) (w i) • collectiveMean (H i) (ν j)) q‖)
      atTop (𝓝 0)) :
    ∀ x ∈ stateCoords H '' densityMatrices d, ∃ y ∈ stateCoords H '' densityMatrices d,
      2 * symbolPhase m D θ * eval x q ≤ eval (fun i => -2 * Real.sin (w i * θ) * y i) q := by
  let f (T : densityMatrices d) := symbolPhase m D θ * eval (stateCoords H T.val) q
  have hf : Continuous f := continuous_const.mul (q.continuous_eval.comp ((continuous_stateCoords H).comp continuous_subtype_val))
  let : CompactSpace (densityMatrices d) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices d)
  obtain ⟨T, hT, hbound⟩ := eventually_spectralAbscissa_le_scaled_symbol H hh _ q ν hν (fun j => r j • U j) hU
  simp only [phaseCoefficient_exp] at hbound
  rw [re_phase_eq_symbolPhase] at hB
  have hlim := hB.const_mul 2
  rintro _ ⟨S, hS, rfl⟩
  refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
  have hS' := le_csSup (isCompact_range hf).bddAbove (mem_range_self (⟨S,hS⟩ : densityMatrices d) (f := f))
  have hs : 2 * sSup (range f) ≤ eval (fun i => -2 * Real.sin (w i * θ) * stateCoords H T i) q := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto hlim
    filter_upwards [hbound ε hε] with j hj
    rw [spectralAbscissa_smul_nonneg (hr j)] at hj ⊢
    calc
      _ = r j * (2 * sSup (Complex.re '' spectrum ℂ (B j))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hBU j) (hr j)).trans hj
  change symbolPhase m D θ * eval (stateCoords H S) q ≤ _ at hS'
  linarith

end Marcinkiewicz.FiniteCutoff
