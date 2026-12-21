module

public import Marcinkiewicz.QuadraticEvaluation
public import Marcinkiewicz.QuadraticEndgame
public import Marcinkiewicz.CollectiveLimit
public import Marcinkiewicz.BodyInterior
public import Marcinkiewicz.SeparatingTuple

/-! # The quadratic sign and the main conclusion in filtration degree two -/

public section

namespace Marcinkiewicz

open FiniteCutoff Filter MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology Pointwise
attribute [local instance] LieRing.ofAssociativeRing

variable {V κ Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every homogeneous quadratic symbol on independent Lie factors in a
polynomial signature cumulant is globally nonnegative. -/
theorem quadratic_symbol_nonneg (b : Module.Basis κ ℝ V) (A : TensorAlgebra ℝ V)
    (X : Ω → List κ → ℝ) (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List κ, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) {r : ℕ}
    (H₀ : LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))
    (H : Fin r → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))
    (hind : LinearIndependent ℝ H) (q : MvPolynomial (Fin r) ℝ) (hq : q.IsHomogeneous 2)
    (hA : A = (H₀ : TensorAlgebra ℝ V) + symmetrisationMap H q) (ξ : Fin r → ℝ) :
    0 ≤ MvPolynomial.eval ξ q := by
  obtain ⟨d, hd, N, hN, _, hM, hMsa⟩ := exists_separating_pure_imaginary_tuple H hind
  let : NeZero d := ⟨hd.ne'⟩
  let M := fun i => observable (TensorAlgebra.lift ℝ N (H i))
  have hiM : LinearIndependent ℝ M := hM
  have hhM (i) : (M i).IsHermitian := (hMsa i).1
  have htM (i) : (M i).transpose = -M i := (hMsa i).2
  obtain ⟨ν, hprob, hopen, hν⟩ := exists_invariant_density_law (d := Fin d)
  let : IsProbabilityMeasure ν := hprob
  let : ν.IsOpenPosMeasure := hopen
  let Z := TensorAlgebra.lift ℝ N H₀
  let E (n : ℕ) := (n : ℝ)⁻¹ • collectiveMean Z n
  let Q (n : ℕ) := symmetrisedMatrixPolynomial (fun i => collectiveMean (M i) n) q
  have hc n : Commute (meanTensorDensity ν n) (E n) :=
    ((meanTensorDensity_commute_collective ν hν n Z).smul_right ((n : ℝ)⁻¹)).smul_right _
  let f (T : densityMatrices (Fin d)) := (-1 : ℂ).re * MvPolynomial.eval (stateCoords M T.val) q
  have hlim : Tendsto (fun n => sSup (Complex.re '' spectrum ℂ ((-1 : ℂ) • Q n + E n))) atTop
      (𝓝 (sSup (range f))) :=
    tendsto_spectralAbscissa_collective_subseq ν hν M hhM q (-1) id tendsto_id E
      (tendsto_norm_inv_smul_collectiveMean Z) hc
  have hs : sSup (range f) ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hu := spectralAbscissa_lift_le_zero_of_skew b A X hg hi he (collectiveTuple N n 1)
      (collectiveTuple_one_skew N hN n)
    have hscaled := spectralAbscissa_smul_nonpos _ hu (s := ((n : ℝ)⁻¹)^2) (sq_nonneg _)
    rw [hA, normalized_lift_quadratic N H₀ H q hq hn] at hscaled
    exact hscaled
  let : CompactSpace (densityMatrices (Fin d)) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices _)
  have hf : Continuous f := continuous_const.mul (q.continuous_eval.comp
    ((continuous_stateCoords M).comp continuous_subtype_val))
  apply nonneg_eval_of_nonneg_on_nhds_zero hq (stateCoords_image_mem_nhds_zero M hiM hhM htM) _ ξ
  rintro _ ⟨T, hT, rfl⟩
  have hl := (le_csSup (isCompact_range hf).bddAbove (mem_range_self (⟨T,hT⟩ : densityMatrices (Fin d)))).trans hs
  simpa only [f, Complex.neg_re, Complex.one_re, neg_one_mul, neg_nonpos] using hl

/-- Under the manuscript's probabilistic hypotheses, membership in filtration
degree two implies both claims of Theorem 1. -/
theorem polynomial_signature_cumulant_of_mem_filtration_two (b : Module.Basis κ ℝ V)
    (A : TensorAlgebra ℝ V) (X : Ω → List κ → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List κ, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ))
    (h₂ : A ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (range (TensorAlgebra.ι ℝ))).toSubmodule)^2) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ))
    (∃ (r : ℕ) (H₀ : L) (H : Fin r → L), A = (H₀ : TensorAlgebra ℝ V) +
      (1/2 : ℝ) • ∑ j, (H j : TensorAlgebra ℝ V)^2) ∧ A ∈ (1 ⊔ L.toSubmodule)^2 := by
  have ha := scalar_eq_zero_of_expected_exp b A X (hg.mono fun _ h => h.1) he
  obtain ⟨r,H₀,H,hind,q,hq,hA⟩ := exists_lie_add_homogeneous_quadratic b A ha h₂
  exact quadratic_decomposition_conclusion H₀ H q hq hA
    (quadratic_symbol_nonneg b A X hg hi he H₀ H hind q hq hA)

end Marcinkiewicz
