module

public import Marcinkiewicz.CutoffPolynomial
public import Marcinkiewicz.ProductStateMoments

/-! # Polynomial moments in the invariant tensor-power model

The ordered-word limit extends by real linearity to the span of pairs of a
collective matrix word and its classical expectation monomial. Concatenation
makes that span closed under multiplication, so it also contains all powers
of a symmetrically quantised polynomial paired with its scalar power.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {ι d : Type*} [Fintype d] [DecidableEq d]

private abbrev WordPair (d : Type*) [Fintype d] [DecidableEq d] :=
  (∀ n, Matrix (Sites d n) (Sites d n) ℂ) × (densityMatrices d → ℝ)

private noncomputable def wordPair (H : ι → Matrix d d ℂ) (w : List ι) : WordPair d :=
  (fun n => (w.map fun i => collectiveMean (H i) n).prod,
   fun T => (w.map (stateCoords H T.val)).prod)

private noncomputable abbrev wordSpan (H : ι → Matrix d d ℂ) :=
  Submodule.span ℝ (range (wordPair H))

private theorem wordSpan_one (H : ι → Matrix d d ℂ) : (1 : WordPair d) ∈ wordSpan H :=
  Submodule.subset_span ⟨[], rfl⟩

private theorem wordSpan_mul (H : ι → Matrix d d ℂ) {a b : WordPair d}
    (ha : a ∈ wordSpan H) (hb : b ∈ wordSpan H) : a*b ∈ wordSpan H := by
  apply Submodule.span_induction₂ (p := fun a b _ _ => a*b ∈ wordSpan H) _ _ _ _ _ _ _ ha hb
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    apply Submodule.subset_span
    exact ⟨u++v, by ext <;> simp [wordPair, List.prod_append]⟩
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    exact add_mul x y z ▸ (wordSpan H).add_mem hx hy
  · intro x y z _ _ _ hy hz
    exact mul_add x y z ▸ (wordSpan H).add_mem hy hz
  · intro r x y _ _ h
    simpa only [smul_mul_assoc] using (wordSpan H).smul_mem r h
  · intro r x y _ _ h
    simpa only [Algebra.mul_smul_comm] using (wordSpan H).smul_mem r h

private theorem wordSpan_pow (H : ι → Matrix d d ℂ) {a : WordPair d} (ha : a ∈ wordSpan H) (k : ℕ) :
    a ^ k ∈ wordSpan H := by
  induction k with
  | zero => simpa only [pow_zero] using wordSpan_one H
  | succ k ih => simpa only [pow_succ] using wordSpan_mul H ih ha

private noncomputable def polynomialPair (H : ι → Matrix d d ℂ) (p : MvPolynomial ι ℝ) : WordPair d :=
  (fun n => symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p,
   fun T => MvPolynomial.eval (stateCoords H T.val) p)

private theorem polynomialPair_mem (H : ι → Matrix d d ℂ) (p : MvPolynomial ι ℝ) :
    polynomialPair H p ∈ wordSpan H := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    convert (wordSpan H).add_mem hp hq using 1
    ext <;> simp [polynomialPair]
  | monomial m c =>
    let w := m.toMultiset.toList
    have hsum (u : List (List ι)) : (u.map (wordPair H)).sum ∈ wordSpan H := by
      induction u with
      | nil => exact (wordSpan H).zero_mem
      | cons v u ih => exact (wordSpan H).add_mem (Submodule.subset_span ⟨v, rfl⟩) ih
    have fst_sum (u : List (List ι)) (n : ℕ) :
        (u.map (wordPair H)).sum.1 n = (u.map fun v => (v.map fun i => collectiveMean (H i) n).prod).sum := by
      induction u with
      | nil => rfl
      | cons v u ih => exact congrArg (((v.map fun i => collectiveMean (H i) n).prod) + ·) ih
    have snd_sum (u : List (List ι)) (T : densityMatrices d) :
        (u.map (wordPair H)).sum.2 T = (u.map fun v => (v.map (stateCoords H T.val)).prod).sum := by
      induction u with
      | nil => rfl
      | cons v u ih => exact congrArg (((v.map (stateCoords H T.val)).prod) + ·) ih
    have hs := (wordSpan H).smul_mem c ((wordSpan H).smul_mem (w.length.factorial : ℝ)⁻¹ (hsum w.permutations))
    convert hs using 1
    apply Prod.ext
    · funext n
      simp only [polynomialPair, symmetrisedMatrixPolynomial_monomial, symmetrisedMatrixProduct,
        Prod.smul_fst, Pi.smul_apply, fst_sum, w]
    · funext T
      simp only [polynomialPair, eval_monomial_multiset, Prod.smul_snd, Pi.smul_apply, snd_sum, smul_eq_mul]
      have hp (v : List ι) (hv : v ∈ w.permutations) :
          (v.map (stateCoords H T.val)).prod = (w.map (stateCoords H T.val)).prod :=
        ((List.perm_of_mem_permutations hv).map _).prod_eq
      rw [List.map_congr_left hp, List.map_const', List.sum_replicate, List.length_permutations]
      simp [nsmul_eq_mul, w, Nat.factorial_ne_zero]

theorem ofReal_stateCoords (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian)
    (T : densityMatrices d) (i : ι) : ((stateCoords H T.val i : ℝ) : ℂ) = (H i*T.val).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star ((H i*T.val).trace) = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hH i).eq,
    (Matrix.nonneg_iff_posSemidef.mp T.property.1).isHermitian.eq, Matrix.trace_mul_comm]

private theorem wordSpan_moments [Nonempty d] (ν : Measure (densityMatrices d)) [IsProbabilityMeasure ν]
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) {a : WordPair d} (ha : a ∈ wordSpan H) :
    Continuous a.2 ∧ Tendsto (fun n => ((a.1 n) * meanTensorDensity ν n).trace) atTop
      (𝓝 ((∫ T, a.2 T ∂ν : ℝ) : ℂ)) := by
  let : CompactSpace (densityMatrices d) := isCompact_iff_compactSpace.mp (isCompact_densityMatrices d)
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, rfl⟩ := h
    constructor
    · change Continuous (fun T : densityMatrices d => (w.map (stateCoords H T.val)).prod)
      induction w with
      | nil => exact continuous_const
      | cons i w ih =>
        exact (((continuous_apply i).comp ((continuous_stateCoords H).comp continuous_subtype_val))).mul ih
    · have h := tendsto_meanTensorDensity_word ν H w
      convert h using 2 <;> try rfl
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with T
      clear h
      change ((w.map (stateCoords H T.val)).prod : ℂ) = _
      induction w with
      | nil => simp
      | cons i w ih => simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul, ofReal_stateCoords H hH T i, ih]
  | zero => exact ⟨continuous_const, by simp⟩
  | add a b _ _ ha hb =>
    refine ⟨ha.1.add hb.1, ?_⟩
    have h := ha.2.add hb.2
    simpa only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Matrix.trace_add,
      integral_add (ha.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hb.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), Complex.ofReal_add] using h
  | smul r a _ ha =>
    refine ⟨continuous_const.smul ha.1, ?_⟩
    have h := ha.2.const_smul r
    simpa only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul,
      integral_smul, integral_const_mul, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] using h

/-- All polynomial power moments of the explicit collective observables converge
under the averaged tensor density to their scalar moments on one-site states. -/
theorem tendsto_meanTensorDensity_polynomial_pow [Nonempty d]
    (ν : Measure (densityMatrices d)) [IsProbabilityMeasure ν]
    (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ) (k : ℕ) :
    Tendsto (fun n => (((symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p)^k) *
      meanTensorDensity ν n).trace) atTop
      (𝓝 ((∫ T : densityMatrices d, (MvPolynomial.eval (stateCoords H T.val) p)^k ∂ν : ℝ) : ℂ)) :=
  (wordSpan_moments ν H hH (wordSpan_pow H (polynomialPair_mem H p) k)).2

end Marcinkiewicz.FiniteCutoff
