module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Spectral bound for the average of unitaries

The manuscript proves Corollary 5 by applying this bound to unitary matrix
developments. The Lean proof in SkewSpectral uses the trace dual.
-/

public section

open MeasureTheory

namespace Marcinkiewicz

theorem re_le_zero_of_exp_eq_integral_unitary
    {A Ω : Type*} [CStarAlgebra A] [Nontrivial A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : A} {U : Ω → A}
    (hu : ∀ᵐ ω ∂μ, U ω ∈ unitary A) (he : NormedSpace.exp B = ∫ ω, U ω ∂μ)
    {z : ℂ} (hz : z ∈ spectrum ℂ B) : z.re ≤ 0 := by
  have hnorm : ‖NormedSpace.exp B‖ ≤ 1 := by
    rw [he]
    simpa using norm_integral_le_of_norm_le_const
      (hu.mono fun _ h => (CStarRing.norm_of_mem_unitary h).le)
  have hz' := (spectrum.norm_le_norm_of_mem (spectrum.exp_mem_exp B hz)).trans hnorm
  simpa only [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Real.exp_le_one_iff] using hz'

end Marcinkiewicz
