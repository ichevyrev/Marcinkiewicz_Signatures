module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Group.Measure

/-! # Full-support invariant probability laws for finite tensor cutoffs -/

public section

open Set MeasureTheory TopologicalSpace

namespace Marcinkiewicz.FiniteCutoff

/-- Giving positive geometric weights to a dense sequence gives a
full-support probability measure, even on a space with isolated points. -/
theorem exists_probability_fullSupport (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SeparableSpace X] [Nonempty X] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure := by
  let p : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  have hp : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  have hp1 : p ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  let ν := ProbabilityTheory.geometricMeasure p
  let u := denseSeq X
  have hu : Measurable u := measurable_of_countable _
  refine ⟨ν.map u, (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance, ⟨?_⟩⟩
  intro U hU hne
  obtain ⟨i, hi⟩ := (denseRange_denseSeq X).exists_mem_open hU hne
  rw [Measure.map_apply hu hU.measurableSet]
  have hsing : 0 < ν {i} := by
    rw [ProbabilityTheory.geometricMeasure_singleton hp]
    exact ENNReal.ofReal_pos.mpr (ProbabilityTheory.geometricMeasure_pos hp hp1 i)
  exact (hsing.trans_le (measure_mono (singleton_subset_iff.mpr hi))).ne'

/-- Averaging any full-support law over a compact group action yields an
invariant probability with full support. -/
theorem exists_invariant_probability_fullSupport
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] (act : G → X → X) (hc : Continuous (Function.uncurry act))
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g*h) x = act g (act h x)) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧
      ∀ g, MeasurePreserving (act g) ν ν := by
  obtain ⟨ν, hν, ho⟩ := exists_probability_fullSupport X
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let haarProb := Measure.haarMeasure K
  have : IsProbabilityMeasure haarProb := ⟨Measure.haarMeasure_self⟩
  let P := haarProb.prod ν
  let a := Function.uncurry act
  have ha : Measurable a := hc.measurable
  have hs : Function.Surjective a := fun x => ⟨(1,x), h1 x⟩
  refine ⟨P.map a, (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance,
    hc.isOpenPosMeasure_map hs, ?_⟩
  intro g
  have hg : Measurable (act g) := hc.comp (continuous_const.prodMk continuous_id) |>.measurable
  refine ⟨hg, ?_⟩
  let m := Prod.map (g * ·) (id : X → X)
  have hmp : MeasurePreserving m P P := (measurePreserving_mul_left haarProb g).prod (MeasurePreserving.id ν)
  have eq : act g ∘ a = a ∘ m := funext fun x => (hmul g x.1 x.2).symm
  rw [Measure.map_map hg ha, eq, ← Measure.map_map ha hmp.measurable, hmp.map_eq]

end Marcinkiewicz.FiniteCutoff
