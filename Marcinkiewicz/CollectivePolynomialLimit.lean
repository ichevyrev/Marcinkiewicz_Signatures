module

public import Marcinkiewicz.CollectiveWordLimit

/-! # The leading tensor weight in a homogeneous Lie symbol -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {ι V d : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]

private theorem sum_bound {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (p : MvPolynomial ι ℝ) (F : MvPolynomial ι ℝ →ₗ[ℝ] B) (C : (ι →₀ ℕ) → ℝ)
    (e : ℝ) (h : ∀ a ∈ p.support, ‖F (MvPolynomial.monomial a 1)‖ ≤ C a * e) :
    ‖F p‖ ≤ (∑ a ∈ p.support, ‖p.coeff a‖ * C a) * e := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  have he : MvPolynomial.monomial a (p.coeff a) = p.coeff a • MvPolynomial.monomial a 1 := by
    simp [MvPolynomial.smul_monomial]
  rw [he, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ ha) (norm_nonneg _)

private theorem component_monomial (w : ι → ℕ) (D : ℕ) (a : ι →₀ ℕ) :
    MvPolynomial.weightedHomogeneousComponent w D (MvPolynomial.monomial a (1 : ℝ)) =
      if Finsupp.weight w a = D then MvPolynomial.monomial a 1 else 0 := by
  classical
  by_cases he : Finsupp.weight w a = D
  · simp only [he, ↓reduceIte]
    ext j
    by_cases hj : a = j
    · subst j; simp [MvPolynomial.coeff_weightedHomogeneousComponent, he]
    · simp [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_monomial, hj]
  · simp only [he, ↓reduceIte]
    ext j
    by_cases hj : a = j
    · subst j; simp [MvPolynomial.coeff_weightedHomogeneousComponent, he]
    · simp [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_monomial, hj]

private theorem weight_toList (a : ι →₀ ℕ) (w : ι → ℕ) :
    (a.toMultiset.toList.map w).sum = Finsupp.weight w a := by
  classical
  have hw (v : List ι) : (v.map w).sum = Finsupp.weight w (v : Multiset ι).toFinsupp := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, map_add, Multiset.toFinsupp_singleton,
        Finsupp.weight_single, one_smul, List.map_cons, List.sum_cons, ih]
  simpa using hw a.toMultiset.toList

/-- All lower tensor weights within the same PBW degree disappear after the
highest-weight normalization. Both errors are bounded by C/R, uniformly for
n ≥ R ≥ 1 and for the specified unit phase. -/
theorem normalized_collective_polynomial_bounds
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (w : ι → ℕ) (hw : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i)
    (hs : ∀ i, star (TensorAlgebra.lift ℝ N (H i)) = -TensorAlgebra.lift ℝ N (H i))
    (p : MvPolynomial ι ℝ) {m : ℕ} (hm : 0 < m) (hp : p.IsHomogeneous m)
    (u : ℂ) (hu : ‖u‖ = 1) :
    let D := p.weightedTotalDegree w
    let q := MvPolynomial.weightedHomogeneousComponent w D p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (R : ℝ), 0 < n → 1 ≤ R → R ≤ n →
      let Y := fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n
      let g := collectiveTuple N n ((R : ℂ)*u)
      let t := symbolNormalization n R m D
      ‖t • TensorAlgebra.lift ℝ g (symmetrisationMap H p) -
        (Complex.I ^ m * u ^ D) • symmetrisedMatrixPolynomial Y q‖ ≤ C * R⁻¹ ∧
      ‖t • traceDualOne (tensorMatrixAction g (symmetrisationMap H p)) -
        symmetrisedMatrixPolynomial (fun i => phaseCoefficient u (w i) • Y i) q‖ ≤ C * R⁻¹ := by
  classical
  let D := p.weightedTotalDegree w
  let ω := MvPolynomial.weightedHomogeneousComponent (R := ℝ) w D
  let words := fun a : ι →₀ ℕ => a.toMultiset.toList
  have hlen (a) (ha : a ∈ p.support) : (words a).length = m := by
    change a.toMultiset.toList.length = m
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    change a.sum (fun _ n => n) = m
    simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp ha)
  have ex (a : p.support) := normalized_collective_word_bounds N H w hw hs (words a)
    (hm.trans_eq (hlen a a.property).symm) D (by
      rw [show ((words a).map w).sum = _ from weight_toList a w]
      exact MvPolynomial.le_weightedTotalDegree w a.property) u hu
  choose K hK hterm using ex
  let C := fun a : ι →₀ ℕ => if ha : a ∈ p.support then K ⟨a, ha⟩ else 0
  refine ⟨∑ a ∈ p.support, ‖p.coeff a‖ * C a, Finset.sum_nonneg (fun a ha =>
    mul_nonneg (norm_nonneg _) (by simpa only [C, ha, ↓reduceDIte] using hK ⟨a, ha⟩)),
      fun n R hn hR hRn => ?_⟩
  let g := collectiveTuple N n ((R : ℂ)*u)
  let t := symbolNormalization n R m D
  let Y := fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n
  let B := (TensorAlgebra.lift ℝ g).toLinearMap.comp (symmetrisationMap H)
  let F := (traceDualOneLinear.restrictScalars ℝ).comp
    ((tensorMatrixAction g).toLinearMap.comp (symmetrisationMap H))
  let α := Complex.I^m * u^D
  let P := (symmetrisedMatrixPolynomial Y).comp ω
  let Q := (symmetrisedMatrixPolynomial (fun i => phaseCoefficient u (w i) • Y i)).comp ω
  let EB := t • B - α • P
  let EF := t • F - Q
  have herrors (a : ι →₀ ℕ) (ha : a ∈ p.support) :
      ‖EB (MvPolynomial.monomial a 1)‖ ≤ C a * R⁻¹ ∧ ‖EF (MvPolynomial.monomial a 1)‖ ≤ C a * R⁻¹ := by
    have hh := hterm ⟨a, ha⟩ n R hn hR hRn
    dsimp only at hh
    have hm' : MvPolynomial.monomial a (1 : ℝ) =
        MvPolynomial.monomial ((words a : List ι) : Multiset ι).toFinsupp 1 := by simp [words]
    have hsym : symmetrisationMap H (MvPolynomial.monomial a 1) = symmetrisedProduct ((words a).map H) :=
      hm' ▸ symmetrisationMap_word H (words a)
    simp only [EB, EF, LinearMap.sub_apply, LinearMap.smul_apply, B, F, P, Q, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.restrictScalars_apply, traceDualOneLinear, LinearMap.coe_mk,
      AddHom.coe_mk, hsym, ω, component_monomial]
    rw [hlen a ha, show ((words a).map w).sum = _ from weight_toList a w] at hh
    by_cases ht : Finsupp.weight w a = D
    · simp only [ht, ↓reduceIte, symmetrisedMatrixPolynomial_monomial, one_smul, C, ha, ↓reduceDIte] at hh ⊢
      exact hh
    · simp only [ht, ↓reduceIte, C, ha, ↓reduceDIte, map_zero, smul_zero, sub_zero] at hh ⊢
      exact hh
  exact ⟨sum_bound p EB C R⁻¹ (fun a ha => (herrors a ha).1),
    sum_bound p EF C R⁻¹ (fun a ha => (herrors a ha).2)⟩

end Marcinkiewicz.FiniteCutoff
