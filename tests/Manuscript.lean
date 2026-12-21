import Lean
import Marcinkiewicz
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Tests of the manuscript statements

Apply the public results to the formulas in the paper. These tests are downstream
of the library, so none of their proofs can be used to prove Theorem 1.
-/

open Marcinkiewicz Marcinkiewicz.FiniteCutoff MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace ManuscriptAudit

variable {V Ω ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)

/-! ## Shuffles and grouplikeness -/

theorem shuffle_nil_left (v : List ι) : shuffles [] v = [v] := by rw [shuffles]

theorem shuffle_nil_right (i : ι) (u : List ι) : shuffles (i :: u) [] = [i :: u] := by rw [shuffles]

theorem shuffle_step (i j : ι) (u v : List ι) :
    shuffles (i :: u) (j :: v) =
      (shuffles u (j :: v)).map (List.cons i) ++ (shuffles (i :: u) v).map (List.cons j) := by
  rw [shuffles]

theorem shuffle_repeat (i : ι) : shuffles [i] [i] = [[i, i], [i, i]] := by simp [shuffles]

theorem grouplike_formula (x : List ι → ℝ) : IsGrouplike x ↔
    x [] = 1 ∧ ∀ u v, x u * x v = ((shuffles u v).map x).sum := Iff.rfl

/-! ## Theorem 1 through Proposition 12 -/

variable (hx : Measurable X)
    (hg : ∀ᵐ ω ∂μ, X ω [] = 1 ∧ ∀ u v, X ω u * X ω v = ((shuffles u v).map (X ω)).sum)
    (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum (fun k : ℕ =>
      b.tensorAlgebra.repr (A ^ k) (FreeMonoid.ofList w) / (k.factorial : ℝ)) (∫ ω, X ω w ∂μ))

include hx hg hi he in
theorem theorem_one :
    (∃ (r : ℕ) (D : (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ))))
       (H : Fin r → (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))),
      A = (D : TensorAlgebra ℝ V) + (1 / 2 : ℝ) • ∑ j, (H j : TensorAlgebra ℝ V) ^ 2) ∧
    A ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ))).toSubmodule) ^ 2 := by
  exact polynomial_signature_cumulant b μ A X hx hg hi he

-- Compose the filtration bound and the quadratic conclusion independently.
include hg hi he in
theorem theorem_one_composed :
    (∃ (r : ℕ) (D : (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ))))
       (H : Fin r → (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))),
      A = (D : TensorAlgebra ℝ V) + (1 / 2 : ℝ) • ∑ j, (H j : TensorAlgebra ℝ V) ^ 2) ∧
    A ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ))).toSubmodule) ^ 2 :=
  polynomial_signature_cumulant_of_mem_filtration_two b A X hg hi he
    (mem_filtration_two_of_expected_exp b A X hg hi he)

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

variable (N : V →ₗ[ℝ] Matrix d d ℂ)

include hg hi he in
omit [Nonempty d] in
theorem lemma_two :
    let Y := fun ω => ∑' w : List ι, X ω w • (w.map fun i => N (b i)).prod
    (∀ᵐ ω ∂μ, Summable (fun w : List ι => ‖X ω w • (w.map fun i => N (b i)).prod‖)) ∧
    MemLp Y 2 μ ∧ (∫ ω, Y ω ∂μ) = NormedSpace.exp (TensorAlgebra.lift ℝ N A) ∧
    (∀ T : Matrix d d ℂ, (∫ ω, Y ω * T * star (Y ω) ∂μ) =
      NormedSpace.exp (LinearMap.toContinuousLinearMap (tensorMatrixAction N A)) T) ∧
    ((∀ v, star (N v) = -N v) → ∀ᵐ ω ∂μ, Y ω ∈ unitary (Matrix d d ℂ)) := by
  obtain ⟨hs, hl, hmean, hsecond, hu⟩ := first_and_second_moments b A X hg hi he N
  exact ⟨hs, hl, hmean, fun T => (hsecond T).2, hu⟩

theorem lemma_three (F : Matrix d d ℂ →L[ℂ] Matrix d d ℂ) (h : ∀ T, 0 ≤ T → 0 ≤ F T)
    (hr : 0 < (spectralRadius ℂ F).toReal) :
    ∃ T : Matrix d d ℂ, T.PosSemidef ∧ T.trace = 1 ∧ F T = ((spectralRadius ℂ F).toReal : ℂ) • T :=
  exists_posSemidef_eigenmatrix_of_spectralRadius F h hr

include hg hi he in
theorem proposition_four :
    let C := tensorMatrixAction N A
    (traceDualOne C).IsHermitian ∧
    2 * (sSup (Complex.re '' spectrum ℂ (TensorAlgebra.lift ℝ N A))) ≤ sSup (Complex.re '' spectrum ℂ C) ∧
      sSup (Complex.re '' spectrum ℂ C) ≤ (sSup (Complex.re '' spectrum ℂ (traceDualOne C))) :=
  spectral_inequalities b A X hg hi he N

include hg hi he in
theorem corollary_five (hN : ∀ v, star (N v) = -N v) :
    sSup (Complex.re '' spectrum ℂ (TensorAlgebra.lift ℝ N A)) ≤ 0 :=
  spectralAbscissa_lift_le_zero_of_skew b A X hg hi he N hN

-- Apply the unitary bound with the packaged conclusion of Lemma 2.

include hg hi he in
theorem corollary_five_from_unitaries (hN : ∀ v, star (N v) = -N v) :
    sSup (Complex.re '' spectrum ℂ (TensorAlgebra.lift ℝ N A)) ≤ 0 := by
  obtain ⟨_, _, hmean, _, hu⟩ := first_and_second_moments b A X hg hi he N
  obtain ⟨z, hz, e⟩ := (isGreatest_sSup_matrix_spectrum (TensorAlgebra.lift ℝ N A) Complex.continuous_re).1
  rw [← e]
  exact re_le_zero_of_exp_eq_integral_unitary (hu hN) hmean.symm hz

variable [Fintype κ] (Y : κ → Matrix d d ℂ) (hy : ∀ i, (Y i).IsHermitian) (p : MvPolynomial κ ℝ)

include hy in
theorem lemma_six :
    let Q := fun n => symmetrisedMatrixPolynomial (fun i => collectiveMean (Y i) n) p
    let f := fun x => MvPolynomial.eval x p
    ∃ x ∈ (stateCoords Y '' densityMatrices d), ∃ y ∈ (stateCoords Y '' densityMatrices d),
      IsMaxOn f (stateCoords Y '' densityMatrices d) x ∧
      IsMaxOn (fun z => |f z|) (stateCoords Y '' densityMatrices d) y ∧
      limsup (fun n => sSup (Complex.re '' spectrum ℂ (Q n))) atTop ≤ f x ∧
      limsup (fun n => ‖Q n‖) atTop ≤ |f y| :=
  collectivePolynomial_upper_bounds Y hy p

variable (ν : Measure (densityMatrices d)) [IsProbabilityMeasure ν]
    (hinv : ∀ u, MeasurePreserving (conjDensity u) ν ν)

include hinv hy p in
omit [Fintype κ] in
theorem lemma_seven :
    (∀ n (Z : Matrix d d ℂ), Commute (meanTensorDensity ν n) (collectiveLie d n Z)) ∧
    ∀ k : ℕ, Tendsto (fun n =>
      ((symmetrisedMatrixPolynomial (fun i => collectiveMean (Y i) n) p)^k * meanTensorDensity ν n).trace)
      atTop (𝓝 ((∫ ρ : densityMatrices d, (MvPolynomial.eval (stateCoords Y ρ.val) p)^k ∂ν : ℝ) : ℂ)) :=
  ⟨(moments_of_mixture ν hinv Y hy).1, (moments_of_mixture ν hinv Y hy).2 p⟩

include hinv hy p in
theorem proposition_eight [ν.IsOpenPosMeasure] (α : ℂ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (E : ∀ j, Matrix (Sites d (t j)) (Sites d (t j)) ℂ)
    (hE : Tendsto (fun j => ‖E j‖) atTop (𝓝 0))
    (hc : ∀ j, Commute (meanTensorDensity ν (t j)) (E j)) :
    let f := fun x => α.re * MvPolynomial.eval x p
    ∃ x ∈ (stateCoords Y '' densityMatrices d),
      IsMaxOn f (stateCoords Y '' densityMatrices d) x ∧
      Tendsto (fun j => sSup (Complex.re '' spectrum ℂ
        (α • symmetrisedMatrixPolynomial (fun i => collectiveMean (Y i) (t j)) p + E j))) atTop (𝓝 (f x)) :=
  collective_spectral_limit ν hinv Y hy p α t ht E hE hc

variable (H : κ → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))
    (hlin : LinearIndependent ℝ H)
    (w : κ → ℕ) (hw : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i)

include hlin in
theorem lemma_nine :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I) (F : V →ₗ[ℝ] Matrix I I ℝ),
      (∀ v, (F v).transpose = - F v) ∧
      let Y' := fun i => (-Complex.I) • Complex.ofRealAm.mapMatrix (TensorAlgebra.lift ℝ F (H i))
      let body := stateCoords Y' '' densityMatrices I
      (∀ i, (Y' i).IsHermitian) ∧ LinearIndependent ℝ Y' ∧
      (∀ x ∈ body, -x ∈ body) ∧ body ∈ 𝓝 0 :=
  exists_separating_real_tuple H hlin

include hlin hw in
theorem lemma_ten (η : ℝ) (hη : 1 < η) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I) (F : V →ₗ[ℝ] Matrix I I ℝ),
      (∀ v, (F v).transpose = - F v) ∧
      let Y' := fun i => (-Complex.I) • Complex.ofRealAm.mapMatrix (TensorAlgebra.lift ℝ F (H i))
      let body := stateCoords Y' '' densityMatrices I
      (∀ i, (Y' i).IsHermitian) ∧ LinearIndependent ℝ Y' ∧
      (∀ x ∈ body, -x ∈ body) ∧ body ∈ 𝓝 0 ∧
      ∀ c : ℕ → ℝ, (∀ h, c h ∈ Icc 0 1) → ∀ y ∈ body, ∃ z ∈ body, ∀ i, c (w i) * y i = η * z i := by
  obtain ⟨I, fi, di, ni, F, hs, hh, hl, hsym, h0, hc⟩ := exists_degree_contracting_real_tuple H hlin w hw hη
  exact ⟨I, fi, di, ni, F, hs, hh, hl, hsym, h0, fun c h => hc c (fun i => h (w i))⟩

variable (hsk : ∀ v, star (N v) = -N v)

include hw hsk in
omit [FiniteDimensional ℝ V] [Fintype κ] in
theorem lemma_eleven (u : List κ) (n : ℕ) (hn : 0 < n) (R θ : ℝ) (hr : 1 ≤ R) :
    let g := collectiveTuple N n ((R : ℂ) * Complex.exp (θ * Complex.I))
    let Z := fun j => TensorAlgebra.lift ℝ g (H j)
    let S := fun j => Z j + star (Z j)
    ‖traceDualOne (tensorMatrixAction g (symmetrisedProduct (u.map H))) -
        symmetrisedMatrixProduct S u‖ ≤
      ((u.length.choose 2 : ℝ) * (u.map (fun j => 2 * ‖TensorAlgebra.lift ℝ N (H j)‖)).prod)
        * (n : ℝ)^(u.length - 1) * R^(u.map w).sum :=
  norm_symmetric_substitution_error_le N hsk H w hw u hn (zero_le_one.trans hr) θ

include hg hi he hw hsk in
theorem proposition_twelve (m : ℕ) (hm : 2 < m) (hp : p.IsHomogeneous m)
    (hrest : A - symmetrisationMap H p ∈
      (1 ⊔ (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ))).toSubmodule) ^ (m-1))
    (θ : ℝ) :
    let D := p.weightedTotalDegree w
    let q := MvPolynomial.weightedHomogeneousComponent w D p
    let Y' := fun j => (-Complex.I) • TensorAlgebra.lift ℝ N (H j)
    let body := stateCoords Y' '' densityMatrices d
    let f := fun x => (Complex.I^m * Complex.exp (θ * Complex.I)^D).re * MvPolynomial.eval x q
    let g := fun y : κ → ℝ => MvPolynomial.eval (fun j => -2 * Real.sin (w j * θ) * y j) q
    ∃ x ∈ body, ∃ y ∈ body, IsMaxOn f body x ∧ IsMaxOn g body y ∧ 2 * f x ≤ g y :=
  angular_comparison b A X hg hi he N hsk H w hw p (by omega : 0 < m) hp hrest θ

/-! ## Additional arguments in Sections 2 and 3 -/

-- Derive unitarity by applying the two-sided action to the identity.

include hg hi he hsk in
omit [Nonempty d] [IsProbabilityMeasure μ] in
theorem unitary_from_identity :
    ∀ᵐ ω ∂μ, (∑' w : List ι, X ω w • (w.map (fun i => N (b i))).prod) ∈ unitary (Matrix d d ℂ) := by
  classical
  let _ := FiniteDimensional.fintypeBasisIndex b
  let a := fun i => N (b i)
  let r := 1 + ∑ i, ‖a i‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have ha (i : ι) : ‖a i‖ ≤ r :=
    (Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [r]; linarith)
  have hrad : 0 < 2 * r := by positivity
  filter_upwards [hg, (weighted_levelNorm_of_expected_exp b A hg hi he hrad).1] with ω h hw
  have hall := hasSum_matrixAction_of_grouplike (X ω) h a 1 hr.le ha
      (hasSum_weighted_words _ hrad.le hw).summable
  let f := fun w : List ι => X ω w • ((w.map fun i => matrixAction (a i)).prod (1 : Matrix d d ℂ))
  have hz : ∀ w : List ι, w ≠ [] → ((w.map fun i => matrixAction (a i)).prod (1 : Matrix d d ℂ)) = 0 := by
    intro w
    induction w with
    | nil => simp
    | cons i w ih =>
      intro _
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      by_cases hw0 : w = []
      · have ht : (a i).conjTranspose = - a i := hsk (b i)
        simp [hw0, matrixAction_apply, ht]
      · rw [ih hw0, map_zero]
  have hs : HasSum f (f []) := hasSum_single [] (fun w hne => by dsimp [f]; rw [hz w hne, smul_zero])
  apply Matrix.mem_unitaryGroup_iff.mpr
  simpa [f, h.1, a, Matrix.star_eq_conjTranspose] using hall.unique hs

-- Use that proof directly in Corollary 5.

include hg hi he hsk in
theorem sign_from_identity : sSup (Complex.re '' spectrum ℂ (TensorAlgebra.lift ℝ N A)) ≤ 0 := by
  have hu := unitary_from_identity b μ A X hg hi he N hsk
  obtain ⟨z, hz, e⟩ := (isGreatest_sSup_matrix_spectrum (TensorAlgebra.lift ℝ N A) Complex.continuous_re).1
  rw [← e]
  exact re_le_zero_of_exp_eq_integral_unitary hu (integral_word_evaluation_eq_exp b A X hg hi he N).symm hz

-- Arbitrary finite word sums in either target algebra converge in mean square.

include hg hi he in
theorem mean_square_convergence {B : Type*} [NormedRing B] [NormedSpace ℝ B] [CompleteSpace B] (a : ι → B) :
    let F := fun (w : List ι) (ω : Ω) => X ω w • (w.map a).prod
    Tendsto (fun s : Finset (List ι) => ∫ ω, ‖(∑ w ∈ s, F w ω) - ∑' w, F w ω‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  classical
  intro F
  let _ := FiniteDimensional.fintypeBasisIndex b
  let r := 1 + ∑ i, ‖a i‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have ha (i : ι) : ‖a i‖ ≤ r :=
    (Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [r]; linarith)
  let Y := fun ω => ∑' w, F w ω
  let G := fun (s : Finset (List ι)) ω => ‖(∑ w ∈ s, F w ω) - Y ω‖ ^ 2
  let T := fun ω => ∑' j, r ^ j * levelNorm (X ω) j
  obtain ⟨hs, hl, _⟩ := random_word_evaluation b A X hg hi he a
  obtain ⟨hw, ht⟩ := weighted_levelNorm_of_expected_exp b A hg hi he hr
  have hL : MemLp Y 2 μ := hl
  have hbound : MemLp (fun ω => T ω * ‖(1 : B)‖ + ‖Y ω‖) 2 μ :=
    (ht.mul_const _).add hL.norm
  suffices Tendsto (fun s => ∫ ω, G s ω ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) by
    simpa only [integral_zero] using this
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hbound.integrable_sq
  · exact hs.mono fun ω h => by
      have hsum : Tendsto (fun s : Finset (List ι) => ∑ w ∈ s, F w ω) atTop (𝓝 (Y ω)) :=
        h.of_norm.hasSum
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hsum.sub (tendsto_const_nhds (x := Y ω))).norm.pow 2
  · refine Eventually.of_forall fun s => ?_
    have hsum : Integrable (fun ω => ∑ w ∈ s, F w ω) μ :=
      integrable_finsetSum s fun w _ => (hi w).smul_const _
    exact (hsum.aestronglyMeasurable.sub hL.aestronglyMeasurable).norm.pow 2
  · refine Eventually.of_forall fun s => hw.mono fun ω h => ?_
    have hsum := hasSum_weighted_words (X ω) hr.le h
    have hfinite : ‖∑ w ∈ s, F w ω‖ ≤ T ω * ‖(1 : B)‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hh := hsum.mul_right ‖(1 : B)‖
      refine le_trans ?_ ((hh.summable.sum_le_tsum s (fun w _ => by positivity)).trans_eq hh.tsum_eq)
      apply Finset.sum_le_sum
      intro w _
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, mul_comm (r ^ w.length), mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_word_eval_le a hr.le ha w) (abs_nonneg _)
    change ‖‖(∑ w ∈ s, F w ω) - Y ω‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left hfinite _)) 2

-- Resolve the test names at elaboration time. An unexpected axiom, including
-- a placeholder proof, must fail the command even when warnings are disabled.
open Lean Elab Command in
run_cmd do
  let tests := [
    ``shuffle_nil_left, ``shuffle_nil_right, ``shuffle_step, ``shuffle_repeat, ``grouplike_formula,
    ``theorem_one, ``theorem_one_composed, ``lemma_two, ``lemma_three, ``proposition_four,
    ``corollary_five, ``corollary_five_from_unitaries, ``lemma_six, ``lemma_seven,
    ``proposition_eight, ``lemma_nine, ``lemma_ten, ``lemma_eleven, ``proposition_twelve,
    ``unitary_from_identity, ``sign_from_identity, ``mean_square_convergence]
  let exports := [``shuffles, ``IsGrouplike, ``polynomial_signature_cumulant,
    ``polynomial_signature_cumulant_mem_lie_add_lie_mul]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in tests ++ exports do
    let extra := (← collectAxioms name).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
  IO.println s!"Passed {tests.length} manuscript tests and checked the axioms of {exports.length} public declarations."

end ManuscriptAudit
