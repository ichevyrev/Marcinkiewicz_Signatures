module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-! # Continuity of finite-dimensional spectral extrema -/

public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Marcinkiewicz

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Every eigenvalue of a complex matrix is approximated by eigenvalues of
each sufficiently close matrix. -/
theorem eventually_exists_mem_spectrum_dist_lt (A : Matrix d d ℂ) {z : ℂ}
    (hz : z ∈ spectrum ℂ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 A, ∃ w ∈ spectrum ℂ B, dist w z < ε := by
  have hc : Continuous (fun B : Matrix d d ℂ => ‖B.charpoly.eval z‖) := by
    simp_rw [Matrix.eval_charpoly]
    fun_prop
  have hz0 : A.charpoly.eval z = 0 := (A.mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
  have hsmall : ∀ᶠ B in 𝓝 A, ‖B.charpoly.eval z‖ < ε ^ Fintype.card d :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [hz0] using pow_pos hε (Fintype.card d))
  filter_upwards [hsmall] with B hB
  by_contra! h
  have split := IsAlgClosed.splits B.charpoly
  have hprod := Multiset.prod_map_le_prod_map₀ (s := B.charpoly.roots)
    (fun _ : ℂ => ε) (fun w : ℂ => ‖z - w‖) (fun _ _ => hε.le) (fun w hw => by
      rw [← dist_eq_norm, dist_comm]
      exact h w (B.mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hw)))
  rw [Multiset.map_const', Multiset.prod_replicate, ← split.natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim] at hprod
  apply hB.not_ge
  convert hprod using 1
  rw [split.eval_eq_prod_roots_of_monic B.charpoly_monic]
  exact (B.charpoly.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun w : ℂ => z - w)).symm

/-- The spectrum of a finite complex matrix varies lower hemicontinuously. -/
theorem lowerHemicontinuous_matrix_spectrum :
    LowerHemicontinuous (spectrum ℂ : Matrix d d ℂ → Set ℂ) := by
  intro A
  apply lowerHemicontinuousAt_iff.mpr
  rintro U hU ⟨z, hz, hzU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  filter_upwards [eventually_exists_mem_spectrum_dist_lt A hz hε] with B hB
  obtain ⟨w, hw, hwz⟩ := hB
  exact ⟨w, hw, hball hwz⟩

/-- On a nonempty finite-dimensional matrix spectrum, every continuous
real-valued function attains its supremum. -/
theorem isGreatest_sSup_matrix_spectrum [Nonempty d] (A : Matrix d d ℂ)
    {f : ℂ → ℝ} (hf : Continuous f) :
    IsGreatest (f '' spectrum ℂ A) (sSup (f '' spectrum ℂ A)) :=
  ((spectrum.isCompact A).image hf).isGreatest_sSup
    ((spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A).image f)

/-- The maximum of any continuous real-valued function on the spectrum is
continuous in the matrix. Taking the real part gives the spectral abscissa. -/
theorem continuous_sSup_matrix_spectrum [Nonempty d] {f : ℂ → ℝ} (hf : Continuous f) :
    Continuous (fun A : Matrix d d ℂ => sSup (f '' spectrum ℂ A)) := by
  apply continuous_iff_continuousAt.mpr
  intro A
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨z, hz, heq⟩ := (isGreatest_sSup_matrix_spectrum A hf).1
    have hu : ((spectrum ℂ A) ∩ f ⁻¹' Ioi l).Nonempty := ⟨z, hz, hl.trans_eq heq.symm⟩
    filter_upwards [lowerHemicontinuousAt_iff.mp (lowerHemicontinuous_matrix_spectrum A)
      _ (isOpen_Ioi.preimage hf) hu] with B hB
    obtain ⟨w, hw, hfw⟩ := hB
    exact hfw.trans_le ((isGreatest_sSup_matrix_spectrum B hf).2 ⟨w, hw, rfl⟩)
  · intro u hu
    have hsub : spectrum ℂ A ⊆ f ⁻¹' Iio u :=
      fun w hw => ((isGreatest_sSup_matrix_spectrum A hf).2 ⟨w, hw, rfl⟩).trans_lt hu
    filter_upwards [upperHemicontinuous_iff_forall_isOpen.mp (upperHemicontinuous_spectrum ℂ (Matrix d d ℂ)) A _
      (isOpen_Iio.preimage hf) hsub] with B hB
    obtain ⟨w, hw, hwmax⟩ := (isGreatest_sSup_matrix_spectrum B hf).1
    exact hwmax.symm.trans_lt (hB hw)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Nontrivial E]

/-- The same spectral maximum is continuous for finite-dimensional complex
operators, with the operator norm topology. -/
theorem continuous_sSup_end_spectrum {f : ℂ → ℝ} (hf : Continuous f) :
    Continuous (fun C : E →L[ℂ] E => sSup (f '' spectrum ℂ C)) := by
  let e := (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E))
  have : Nonempty (Fin (Module.finrank ℂ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have hc := (continuous_sSup_matrix_spectrum (d := Fin (Module.finrank ℂ E)) hf).comp
    e.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def, AlgEquiv.toLinearMap_apply, AlgEquiv.spectrum_eq] using hc

/-- A comparison of spectral extrema on a dense family extends to every
parameter, in a form giving an actual eigenvalue on the right. -/
theorem exists_mem_spectrum_le_of_dense [Nonempty d] {P : Type*} [TopologicalSpace P]
    {C : P → E →L[ℂ] E} {B : P → Matrix d d ℂ} (hC : Continuous C) (hB : Continuous B)
    {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) {S : Set P} (hS : Dense S)
    (h : ∀ p ∈ S, ∀ z ∈ spectrum ℂ (C p), ∃ w ∈ spectrum ℂ (B p), f z ≤ g w)
    (p : P) {z : ℂ} (hz : z ∈ spectrum ℂ (C p)) :
    ∃ w ∈ spectrum ℂ (B p), f z ≤ g w := by
  have hmax (p : P) : IsGreatest (f '' spectrum ℂ (C p)) (sSup (f '' spectrum ℂ (C p))) :=
    ((spectrum.isCompact (C p)).image hf).isGreatest_sSup
      ((spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (C p)).image f)
  have hclosed := isClosed_le ((continuous_sSup_end_spectrum hf).comp hC)
    ((continuous_sSup_matrix_spectrum hg).comp hB)
  have hsub : S ⊆ {p | sSup (f '' spectrum ℂ (C p)) ≤ sSup (g '' spectrum ℂ (B p))} := by
    intro q hq
    obtain ⟨v, hv, heq⟩ := (hmax q).1
    obtain ⟨w, hw, hle⟩ := h q hq v hv
    exact heq.symm.trans_le (hle.trans ((isGreatest_sSup_matrix_spectrum (B q) hg).2 ⟨w, hw, rfl⟩))
  have hup := (closure_minimal hsub hclosed) (hS p)
  obtain ⟨w, hw, heq⟩ := (isGreatest_sSup_matrix_spectrum (B p) hg).1
  exact ⟨w, hw, ((hmax p).2 ⟨z, hz, rfl⟩).trans (hup.trans_eq heq.symm)⟩

end Marcinkiewicz
