module

public import Marcinkiewicz.CutoffWord
public import Marcinkiewicz.MatrixPolynomial
public import Marcinkiewicz.HermitianMeasurement
public import Marcinkiewicz.JointBody
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Upper spectral bound for finite collective quantisation

Symmetric substitution on finite tensor powers has asymptotic numerical upper
bound equal to the one-site classical bound, for every real polynomial.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

variable {o d ι : Type*} [Fintype o] [DecidableEq o] [Fintype d] [DecidableEq d] [Fintype ι]

omit [Fintype ι] in
private theorem eval_monomial_list [DecidableEq ι] (w : List ι) (c : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (w : Multiset ι).toFinsupp c) = c * (w.map x).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      MvPolynomial.monomial_single_add, map_mul, pow_one, MvPolynomial.eval_X, ih, List.map_cons, List.prod_cons]
    ring

omit [Fintype ι] in
theorem eval_monomial_multiset (m : ι →₀ ℕ) (c : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial m c) = c * (m.toMultiset.toList.map x).prod := by
  classical
  simpa only [Multiset.coe_toList, Finsupp.toMultiset_toFinsupp] using
    eval_monomial_list m.toMultiset.toList c x

omit [DecidableEq o] in
theorem Measurement.integrate_add (E : Measurement o d) (f g : o → ℝ) :
    E.integrate (fun u => f u + g u) = E.integrate f + E.integrate g := by
  simp only [Measurement.integrate, add_smul, Finset.sum_add_distrib]

/-- Every symmetrically quantised polynomial differs in operator norm by `o(1)` from
the product measurement of its commutative evaluation on the empirical coordinates. -/
theorem Measurement.tendsto_symmetrisedPolynomial_sub_empirical (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    (p : MvPolynomial ι ℝ) :
    Tendsto (fun n => ‖symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p -
      (E.product n).integrate (fun a => MvPolynomial.eval (empiricalMean z n a) p)‖) atTop (𝓝 0) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have H' := (E.tendsto_symmetrisedWord_sub_empirical z H hH m.toMultiset.toList).const_mul ‖c‖
    rw [mul_zero] at H'
    exact H'.congr (fun n => by
      simp only [symmetrisedMatrixPolynomial_monomial, eval_monomial_multiset, Measurement.integrate_mul,
        ← smul_sub, norm_smul])
  | add p q hp hq =>
    have hs := hp.add hq
    rw [add_zero] at hs
    apply squeeze_zero (fun _ => norm_nonneg _) _ hs
    intro n
    simp only [map_add, Measurement.integrate_add, add_sub_add_comm]
    exact norm_add_le _ _

omit [DecidableEq o] in
private theorem Measurement.integrate_isSelfAdjoint (E : Measurement o d) (f : o → ℝ) :
    IsSelfAdjoint (E.integrate f) := by
  apply isSelfAdjoint_sum
  intro i _
  change star (f i • E.effect i) = _
  rw [star_smul, star_trivial, (IsSelfAdjoint.of_nonneg (E.nonneg i)).star_eq]

/-- The upper bound in Lemma 6, for the explicit finite collective
representation and its one-site joint body. The bound is in matrix order. -/
theorem Measurement.eventually_symmetrisedPolynomial_le (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    (p : MvPolynomial ι ℝ) {M : ℝ} (hM : ∀ x ∈ E.jointBody z, MvPolynomial.eval x p ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p ≤ (M+ε) • 1 := by
  let A (n : ℕ) := symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p
  let B (n : ℕ) := (E.product n).integrate (fun a => MvPolynomial.eval (empiricalMean z n a) p)
  have he : Tendsto (fun n => ‖A n-B n‖) atTop (𝓝 0) := E.tendsto_symmetrisedPolynomial_sub_empirical z H hH p
  have hb := E.eventually_integrate_empiricalMean_le z (fun x => MvPolynomial.eval x p)
    p.continuous_eval hM (half_pos hε)
  filter_upwards [he.eventually_lt_const (half_pos hε), hb] with n hn hBn
  have hHsa (i : ι) : IsSelfAdjoint (H i) := hH i ▸ E.integrate_isSelfAdjoint (fun u => z u i)
  have hAsa : IsSelfAdjoint (A n) := by
    refine isHermitian_symmetrisedMatrixPolynomial _ (fun i => ?_) _
    change star ((n : ℝ)⁻¹ • collectiveLie d n (H i)) = _
    rw [star_smul, star_trivial, ← collectiveLie_star, (hHsa i).star_eq]
    rfl
  have hBsa : IsSelfAdjoint (B n) := (E.product n).integrate_isSelfAdjoint _
  have hab : A n-B n ≤ ‖A n-B n‖ • (1 : Matrix (Sites d n) (Sites d n) ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self
      (A n-B n) (hAsa.sub hBsa)
  have hlo : A n-B n ≤ (ε/2) • 1 := hab.trans (smul_le_smul_of_nonneg_right hn.le zero_le_one)
  have final := add_le_add hlo (show B n ≤ (M+ε/2) • 1 from hBn)
  rw [sub_add_cancel, ← add_smul, show ε/2+(M+ε/2) = M+ε by ring] at final
  exact final

/-- Every real polynomial evaluated symmetrically in the normalized tensor means
is eventually bounded above by any strict upper bound on its one-site density-matrix
values. Both the representation and its body are explicit. -/
theorem eventually_collectivePolynomial_le [Nonempty d] (H : ι → Matrix d d ℂ)
    (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ) {M : ℝ}
    (hM : ∀ T ∈ densityMatrices d, MvPolynomial.eval (stateCoords H T) p ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p ≤
      (M+ε) • 1 := by
  classical
  obtain ⟨E, z, he⟩ := exists_measurement_of_hermitian H hH
  apply E.eventually_symmetrisedPolynomial_le z H he p _ hε
  rw [jointBody_eq_stateCoords_image E z H he]
  rintro _ ⟨T, hT, rfl⟩
  exact hM T hT


/-- Collective means of Hermitian observables are Hermitian. -/
theorem isHermitian_collectiveMean {X : Matrix d d ℂ} (hX : X.IsHermitian) (n : ℕ) :
    (collectiveMean X n).IsHermitian := by
  change star ((n : ℝ)⁻¹ • collectiveLie d n X) = _
  rw [star_smul, star_trivial, ← collectiveLie_star, (show star X = X from hX)]
  rfl

instance instNonemptySites [Nonempty d] (n : ℕ) : Nonempty (Sites d n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih => exact ⟨(Classical.choice ih, Classical.arbitrary d)⟩

/-- An absolute one-site bound controls the operator norm of the symmetrically
quantised polynomial, up to every positive error at large tensor powers. -/
theorem eventually_norm_collectivePolynomial_le [Nonempty d] (H : ι → Matrix d d ℂ)
    (hH : ∀ i, (H i).IsHermitian) (p : MvPolynomial ι ℝ) {M : ℝ}
    (hM : ∀ T ∈ densityMatrices d, |MvPolynomial.eval (stateCoords H T) p| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p‖ ≤ M+ε := by
  obtain ⟨T, hT, -⟩ := exists_density_of_eigenvalue (Matrix.isHermitian_zero (n := d) (α := ℂ))
    (Classical.arbitrary d)
  have hnonneg : 0 ≤ M+ε := add_nonneg ((abs_nonneg _).trans (hM T hT)) hε.le
  have hp := eventually_collectivePolynomial_le H hH p (fun T hT => (abs_le.mp (hM T hT)).2) hε
  have hn := eventually_collectivePolynomial_le H hH (-p) (M := M) (by
    intro T hT
    rw [map_neg]
    linarith [(abs_le.mp (hM T hT)).1]) hε
  filter_upwards [hp, hn] with n hu hl
  rw [map_neg] at hl
  have hsa := isHermitian_symmetrisedMatrixPolynomial _ (fun i => isHermitian_collectiveMean (hH i) n) p
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le (neg_le.mp hl) hu (show IsSelfAdjoint _ from hsa)
  simpa only [norm_neg, norm_smul, norm_one, mul_one, max_self, Real.norm_of_nonneg hnonneg] using h

end Marcinkiewicz.FiniteCutoff
