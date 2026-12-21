module

public import Marcinkiewicz.Symmetrisation
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finsupp.Multiset

/-! # Leading polynomials of filtered elements

In basis coordinates of a Lie algebra, a commutative monomial has a
well-defined fully symmetrised evaluation in the associative algebra. A
nonzero class of filtration degree `k` has a nonzero homogeneous polynomial
representative of degree `k`, detected at a real linear functional. This
argument needs spanning by ordered words, without PBW linear independence.
-/

@[expose] public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

variable {A ι : Type*} [Ring A] [Algebra ℝ A] {L : LieSubalgebra ℝ A}

theorem symmetrisedProduct_eq_of_perm {u v : List L} (h : u.Perm v) :
    symmetrisedProduct u = symmetrisedProduct v := by
  simp only [symmetrisedProduct, h.length_eq, (h.permutations.map lieWordProduct).sum_eq]

/-- The order-independent symmetrised evaluation of commuting monomials at Lie factors,
extended by real linearity to the polynomial algebra. -/
noncomputable def symmetrisationMap (b : ι → L) : MvPolynomial ι ℝ →ₗ[ℝ] A :=
  (MvPolynomial.basisMonomials ι ℝ).constr ℝ fun m =>
    symmetrisedProduct (m.toMultiset.toList.map b)

/-- The choice of list representing the exponent multiset does not affect the evaluation. -/
theorem symmetrisationMap_word [DecidableEq ι] (b : ι → L) (w : List ι) :
    symmetrisationMap b (MvPolynomial.monomial (w : Multiset ι).toFinsupp 1) =
      symmetrisedProduct (w.map b) := by
  let m := (w : Multiset ι).toFinsupp
  change (MvPolynomial.basisMonomials ι ℝ).constr ℝ _ ((MvPolynomial.basisMonomials ι ℝ) m) = _
  rw [Module.Basis.constr_basis]
  apply symmetrisedProduct_eq_of_perm
  apply List.Perm.map
  apply Multiset.coe_eq_coe.mp
  simp [m]

open scoped Pointwise

private theorem exists_word_of_mem_pow (b : ι → L) {k : ℕ} {a : A}
    (ha : a ∈ (insert 1 (Set.range fun i => (b i : A))) ^ k) :
    ∃ w : List ι, w.length ≤ k ∧ lieWordProduct (w.map b) = a := by
  induction k generalizing a with
  | zero =>
    have he : a = 1 := by simpa using ha
    exact ⟨[], le_rfl, he.symm⟩
  | succ k ih =>
    rw [pow_succ', Set.mem_mul] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := ih hy
    rcases hx with rfl | ⟨i, rfl⟩
    · exact ⟨w, Nat.le_succ_of_le hw, (one_mul _).symm⟩
    · exact ⟨i :: w, Nat.succ_le_succ hw, rfl⟩

/-- A filtration step is spanned by bounded-length ordered words in any chosen Lie basis. -/
theorem filtration_le_span_basis_words (b : Module.Basis ι ℝ L) (k : ℕ) :
    (1 ⊔ L.toSubmodule) ^ k ≤ Submodule.span ℝ
      ((fun w : List ι => lieWordProduct (w.map b)) '' {w | w.length ≤ k}) := by
  have hb : Submodule.span ℝ (Set.range fun i => (b i : A)) = L.toSubmodule :=
    (Submodule.span_range_subtype_eq_top_iff L.toSubmodule (fun i => (b i).property)).mp b.span_eq
  have hF : Submodule.span ℝ (insert 1 (Set.range fun i => (b i : A))) = 1 ⊔ L.toSubmodule := by
    rw [Submodule.span_insert, hb, ← Submodule.one_eq_span]
  rw [← hF, Submodule.span_pow]
  apply Submodule.span_mono
  intro x hx
  exact exists_word_of_mem_pow b hx

/-- Every element of filtration degree at most `k+1` is a symmetrised homogeneous
polynomial of degree `k+1`, up to an element of filtration degree at most `k`. -/
theorem exists_homogeneous_representative (b : Module.Basis ι ℝ L) {a : A} {k : ℕ}
    (ha : a ∈ (1 ⊔ L.toSubmodule) ^ (k + 1)) :
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous (k + 1) ∧
      a - symmetrisationMap b p ∈ (1 ⊔ L.toSubmodule) ^ k := by
  classical
  let lower := (1 ⊔ L.toSubmodule) ^ k
  let upper := (MvPolynomial.homogeneousSubmodule ι ℝ (k + 1)).map (symmetrisationMap b)
  have hspan : Submodule.span ℝ
      ((fun w : List ι => lieWordProduct (w.map b)) '' {w | w.length ≤ k+1}) ≤ lower ⊔ upper := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    by_cases h : w.length ≤ k
    · apply (le_sup_left : lower ≤ lower ⊔ upper)
      have hn : (w.map b).length ≤ k := by simpa using h
      exact pow_le_pow_right' (le_sup_left : 1 ≤ 1 ⊔ L.toSubmodule) hn (lieWordProduct_mem _)
    · have hlen : w.length = k + 1 := by change w.length ≤ k+1 at hw; omega
      let m := (w : Multiset ι).toFinsupp
      have hm : m.degree = k + 1 := by
        change (w : Multiset ι).toFinsupp.sum (fun _ => id) = k+1
        simp [hlen]
      have hsym : symmetrisedProduct (w.map b) ∈ upper :=
        ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial _ hm,
          symmetrisationMap_word b w⟩
      have hd : lieWordProduct (w.map b) - symmetrisedProduct (w.map b) ∈ lower := by
        simpa [lower, hlen] using lieWordProduct_sub_symmetrisedProduct_mem (w.map b)
      exact Submodule.mem_sup.mpr ⟨_, hd, _, hsym, sub_add_cancel _ _⟩
  obtain ⟨z, hz, _, ⟨p, hp, rfl⟩, h⟩ := Submodule.mem_sup.mp (hspan (filtration_le_span_basis_words b _ ha))
  exact ⟨p, hp, by simpa [← h] using hz⟩

/-- A nonzero leading class has a homogeneous representative that is nonzero at a real covector. -/
theorem exists_nonvanishing_leading_polynomial (b : Module.Basis ι ℝ L) {a : A} {k : ℕ}
    (ha : a ∈ (1 ⊔ L.toSubmodule) ^ (k + 1)) (hprev : a ∉ (1 ⊔ L.toSubmodule) ^ k) :
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous (k + 1) ∧
      a - symmetrisationMap b p ∈ (1 ⊔ L.toSubmodule) ^ k ∧
      ∃ ξ : Module.Dual ℝ L, MvPolynomial.eval (fun i => ξ (b i)) p ≠ 0 := by
  obtain ⟨p, hp, hd⟩ := exists_homogeneous_representative b ha
  refine ⟨p, hp, hd, ?_⟩
  by_contra! hzero
  have hp0 : p = 0 := MvPolynomial.funext fun z => by
    simpa using hzero (b.constr ℝ z)
  exact hprev (by simpa [hp0] using hd)

/-- Renaming polynomial variables merely relabels the Lie factors used by symmetrisation. -/
theorem symmetrisationMap_rename {κ : Type*} (b : ι → L) (f : κ → ι) (p : MvPolynomial κ ℝ) :
    symmetrisationMap b (MvPolynomial.rename f p) = symmetrisationMap (b ∘ f) p := by
  suffices H : (symmetrisationMap b).comp (MvPolynomial.rename f).toLinearMap =
      symmetrisationMap (b ∘ f) from LinearMap.congr_fun H p
  apply (MvPolynomial.basisMonomials κ ℝ).ext
  intro m
  change symmetrisationMap b (MvPolynomial.rename f (MvPolynomial.monomial m 1)) = _
  rw [MvPolynomial.rename_monomial]
  change (MvPolynomial.basisMonomials ι ℝ).constr ℝ _ ((MvPolynomial.basisMonomials ι ℝ) _) =
    (MvPolynomial.basisMonomials κ ℝ).constr ℝ _ ((MvPolynomial.basisMonomials κ ℝ) m)
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  apply symmetrisedProduct_eq_of_perm
  rw [← List.map_map]
  apply List.Perm.map
  apply Multiset.coe_eq_coe.mp
  simp only [Multiset.coe_toList, ← Multiset.map_coe, ← Finsupp.toMultiset_map]

/-- The nonvanishing representative uses only finitely many independent Lie factors. -/
theorem exists_finite_leading_polynomial (b : Module.Basis ι ℝ L) {a : A} {k : ℕ}
    (ha : a ∈ (1 ⊔ L.toSubmodule) ^ (k + 1)) (hprev : a ∉ (1 ⊔ L.toSubmodule) ^ k) :
    ∃ (d : ℕ) (f : Fin d → ι), Function.Injective f ∧
      ∃ q : MvPolynomial (Fin d) ℝ, q.IsHomogeneous (k + 1) ∧
        a - symmetrisationMap (fun j => b (f j)) q ∈ (1 ⊔ L.toSubmodule) ^ k ∧
        ∃ ξ : Module.Dual ℝ L, MvPolynomial.eval (fun j => ξ (b (f j))) q ≠ 0 := by
  obtain ⟨p, hp, hd, ξ, hξ⟩ := exists_nonvanishing_leading_polynomial b ha hprev
  obtain ⟨d, f, hf, q, rfl⟩ := p.exists_fin_rename
  exact ⟨d, f, hf, q, (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff hf).mp hp,
    by simpa only [symmetrisationMap_rename, Function.comp_def] using hd, ξ,
    by simpa only [MvPolynomial.eval_rename, Function.comp_def] using hξ⟩

private theorem wordProduct_mem_weight_layer (G : Submodule ℝ A) (b : ι → L) (w : ι → ℕ)
    (hb : ∀ i, (b i : A) ∈ G ^ w i) (u : List ι) :
    lieWordProduct (u.map b) ∈ G ^ (u.map w).sum := by
  induction u with
  | nil => exact Submodule.one_le.mp (by simp)
  | cons i u ih =>
    rw [List.map_cons, List.sum_cons, pow_add]
    exact Submodule.mul_mem_mul (hb i) ih

private theorem weight_toFinsupp_list [DecidableEq ι] (w : ι → ℕ) (u : List ι) :
    Finsupp.weight w (u : Multiset ι).toFinsupp = (u.map w).sum := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, map_add, Multiset.toFinsupp_singleton,
      Finsupp.weight_single, one_smul, ih, List.map_cons, List.sum_cons]

/-- Symmetrisation takes each weighted homogeneous polynomial to the corresponding tensor
layer whenever its Lie factors belong to the prescribed powers of the generator submodule. -/
theorem symmetrisationMap_mem_weight_layer (G : Submodule ℝ A) (b : ι → L) (w : ι → ℕ)
    (hb : ∀ i, (b i : A) ∈ G ^ w i) {D : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.IsWeightedHomogeneous w D) : symmetrisationMap b p ∈ G ^ D := by
  classical
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih₁ ih₂ => simpa only [map_add] using Submodule.add_mem _ ih₁ ih₂
  | monomial d c hd =>
    let u := d.toMultiset.toList
    have hu : (u : Multiset ι).toFinsupp = d := by simp [u]
    have hw : (u.map w).sum = D := by rw [← weight_toFinsupp_list, hu, hd]
    have hc : MvPolynomial.monomial d c = c • MvPolynomial.monomial (u : Multiset ι).toFinsupp 1 := by
      simp [hu, MvPolynomial.smul_monomial]
    rw [hc, map_smul, symmetrisationMap_word, symmetrisedProduct, ← List.map_permutations]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    apply list_sum_mem
    intro x hx
    obtain ⟨_, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have hs := ((List.perm_of_mem_permutations hv).map w).sum_eq
    simpa only [hs, hw] using wordProduct_mem_weight_layer G b w hb v

/-- Every finite tensor polynomial has a least PBW filtration degree. -/
theorem exists_minimal_tensor_filtration {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : TensorAlgebra ℝ V) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    ∃ k : ℕ, a ∈ (1 ⊔ L.toSubmodule) ^ k ∧ ∀ j < k, a ∉ (1 ⊔ L.toSubmodule) ^ j := by
  classical
  let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
  let F : Submodule ℝ (TensorAlgebra ℝ V) := 1 ⊔ L.toSubmodule
  have hOne : 1 ≤ F := le_sup_left
  have h : ∃ k : ℕ, a ∈ F ^ k := by
    induction a using TensorAlgebra.induction with
    | algebraMap r => exact ⟨0, by simp⟩
    | ι v =>
      refine ⟨1, ?_⟩
      rw [pow_one]
      apply (le_sup_right : L.toSubmodule ≤ F)
      exact LieSubalgebra.subset_lieSpan (Set.mem_range_self v)
    | mul x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i+j, by rw [pow_add]; exact Submodule.mul_mem_mul hi hj⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨max i j, Submodule.add_mem _ (pow_le_pow_right' hOne (le_max_left _ _) hi)
        (pow_le_pow_right' hOne (le_max_right _ _) hj)⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

/-- The concrete Lie polynomials admit a basis of positive tensor-homogeneous elements.
The `h`-th tensor layer is the `h`-th power of the generator submodule. -/
theorem exists_homogeneous_lie_basis (V : Type*) [AddCommGroup V] [Module ℝ V] :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    ∃ (I : Set L) (b : Module.Basis I ℝ L) (w : I → ℕ), ∀ i, 0 < w i ∧
      (b i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ : V →ₗ[ℝ] TensorAlgebra ℝ V).range ^ w i := by
  classical
  let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
  let G := (TensorAlgebra.ι ℝ : V →ₗ[ℝ] TensorAlgebra ℝ V).range
  let S : Set L := {x | ∃ n : ℕ, 0 < n ∧ (x : TensorAlgebra ℝ V) ∈ G ^ n}
  have bracket {x y : L} (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S := by
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    refine ⟨i+j, by omega, ?_⟩
    change (x : TensorAlgebra ℝ V) * y - (y : TensorAlgebra ℝ V) * x ∈ G ^ (i+j)
    apply Submodule.sub_mem
    · rw [pow_add]
      exact Submodule.mul_mem_mul hx hy
    · rw [Nat.add_comm i j, pow_add]
      exact Submodule.mul_mem_mul hy hx
  have bracket_span {x y : L} (hx : x ∈ Submodule.span ℝ S) (hy : y ∈ Submodule.span ℝ S) :
      ⁅x, y⁆ ∈ Submodule.span ℝ S := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy => exact Submodule.subset_span (bracket hx hy)
    | zero_left y hy => simp
    | zero_right x hx => simp
    | add_left x y z _ _ _ hx hy => simp [Submodule.add_mem _ hx hy]
    | add_right x y z _ _ _ hx hy => simp [Submodule.add_mem _ hx hy]
    | smul_left r x y _ _ h => simp [Submodule.smul_mem _ r h]
    | smul_right r x y _ _ h => simp [Submodule.smul_mem _ r h]
  have hspan : ⊤ ≤ Submodule.span ℝ S := by
    rintro ⟨x, hx⟩ _
    refine LieSubalgebra.lieSpan_induction ℝ (s := Set.range (TensorAlgebra.ι ℝ))
      (p := fun y hy => (⟨y, hy⟩ : L) ∈ Submodule.span ℝ S)
      ?_ (Submodule.zero_mem _) ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      apply Submodule.subset_span
      refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]
      exact LinearMap.mem_range_self _ v
    · exact fun _ _ _ _ => Submodule.add_mem _
    · exact fun r _ _ => Submodule.smul_mem _ r
    · exact fun _ _ _ _ => bracket_span
  let b := Module.Basis.ofSpan hspan
  have hhom (i : _) : b i ∈ S := Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
  choose w hw using hhom
  exact ⟨_, b, w, hw⟩

/-- Starting with the contradiction hypothesis of the main theorem produces a finite,
homogeneous Lie family and a nonvanishing ordinary polynomial in the highest PBW layer. -/
theorem exists_leading_polynomial_of_not_mem_filtration_two {V : Type*}
    [AddCommGroup V] [Module ℝ V] (a : TensorAlgebra ℝ V) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    let F : Submodule ℝ (TensorAlgebra ℝ V) := 1 ⊔ L.toSubmodule
    a ∉ F ^ 2 → ∃ (m d : ℕ) (H : Fin d → L) (w : Fin d → ℕ) (p : MvPolynomial (Fin d) ℝ),
      2 < m ∧ a ∈ F ^ m ∧ a ∉ F ^ (m-1) ∧ LinearIndependent ℝ H ∧
      (∀ j, 0 < w j ∧ (H j : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w j) ∧
      p.IsHomogeneous m ∧ a - symmetrisationMap H p ∈ F ^ (m-1) ∧
      ∃ ξ : Module.Dual ℝ L, MvPolynomial.eval (fun j => ξ (H j)) p ≠ 0 := by
  intro L F h₂
  obtain ⟨m, hm, hmin⟩ := exists_minimal_tensor_filtration a
  have hgt : 2 < m := lt_of_not_ge fun h => h₂ (pow_le_pow_right' (le_sup_left : 1 ≤ F) h hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨I, b, w, hw⟩ := exists_homogeneous_lie_basis V
  have hk := hmin k (Nat.lt_succ_self k)
  obtain ⟨d, f, hf, p, hp, hd, hξ⟩ := exists_finite_leading_polynomial b hm hk
  exact ⟨k+1, d, _, w ∘ f, p, hgt, hm, hk, b.linearIndependent.comp f hf,
    fun j => hw (f j), hp, hd, hξ⟩

/-- Selecting the largest weight among the monomials of a nonzero homogeneous polynomial
preserves ordinary homogeneity and gives a nonvanishing weighted homogeneous component. -/
theorem top_weight_component {p : MvPolynomial ι ℝ} {m : ℕ} (hm : p.IsHomogeneous m)
    (hp : p ≠ 0) (w : ι → ℕ) :
    let D := p.weightedTotalDegree w
    let q := MvPolynomial.weightedHomogeneousComponent w D p
    q.IsHomogeneous m ∧ q.IsWeightedHomogeneous w D ∧ ∃ x : ι → ℝ, MvPolynomial.eval x q ≠ 0 := by
  classical
  let D := p.weightedTotalDegree w
  let q := MvPolynomial.weightedHomogeneousComponent w D p
  change q.IsHomogeneous m ∧ q.IsWeightedHomogeneous w D ∧ _
  refine ⟨?_, MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous D p, ?_⟩
  · intro d hd
    have hmem := MvPolynomial.mem_support_iff.mpr hd
    rw [show q.support = _ from MvPolynomial.support_weightedHomogeneousComponent D p] at hmem
    exact hm (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hmem).1)
  · obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup p.support (MvPolynomial.support_nonempty.mpr hp)
      (Finsupp.weight w)
    have hn : q ≠ 0 := by
      apply MvPolynomial.support_nonempty.mp
      refine ⟨d, ?_⟩
      rw [show q.support = _ from MvPolynomial.support_weightedHomogeneousComponent D p]
      exact Finset.mem_filter.mpr ⟨hd, he.symm⟩
    by_contra! h
    exact hn (MvPolynomial.funext (by simpa using h))

/-- Within a fixed leading filtration class, minimizing the largest weight chooses a
representative whose top weighted component still has nonzero image in that class's
quotient. This gives a genuine leading tensor even without assuming PBW independence. -/
theorem exists_weighted_leading_representative (b : ι → L) (w : ι → ℕ)
    {a : A} {lower : Submodule ℝ A} {m : ℕ} (ha : a ∉ lower)
    (hex : ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous m ∧ a - symmetrisationMap b p ∈ lower) :
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous m ∧ a - symmetrisationMap b p ∈ lower ∧
      symmetrisationMap b (MvPolynomial.weightedHomogeneousComponent w (p.weightedTotalDegree w) p)
        ∉ lower := by
  classical
  let admissible (D : ℕ) := ∃ p : MvPolynomial ι ℝ,
    p.IsHomogeneous m ∧ a - symmetrisationMap b p ∈ lower ∧ p.weightedTotalDegree w = D
  have h : ∃ D, admissible D := by
    obtain ⟨p, hp, hd⟩ := hex
    exact ⟨_, p, hp, hd, rfl⟩
  obtain ⟨p, hp, hd, hD⟩ := Nat.find_spec h
  refine ⟨p, hp, hd, ?_⟩
  let D := p.weightedTotalDegree w
  let q := MvPolynomial.weightedHomogeneousComponent w D p
  change symmetrisationMap b q ∉ lower
  intro hq
  have hp0 : p ≠ 0 := fun he => ha (by simpa [he] using hd)
  have hsub : a - symmetrisationMap b (p - q) ∈ lower := by
    rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact lower.add_mem hd hq
  have hn : p-q ≠ 0 := fun he => ha (by simpa [he] using hsub)
  obtain ⟨d, hmem, hdeg⟩ := Finset.exists_mem_eq_sup (p-q).support
    (MvPolynomial.support_nonempty.mpr hn) (Finsupp.weight w)
  have hcoeff := MvPolynomial.mem_support_iff.mp hmem
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_weightedHomogeneousComponent] at hcoeff
  have hne : Finsupp.weight w d ≠ D := fun he => hcoeff (by simp [he])
  have hdmem : d ∈ p.support := MvPolynomial.mem_support_iff.mpr (by simpa [hne] using hcoeff)
  have hlt : (p-q).weightedTotalDegree w < Nat.find h := by
    rw [← hD]
    exact hdeg.trans_lt (lt_of_le_of_ne (MvPolynomial.le_weightedTotalDegree w hdmem) hne)
  exact Nat.find_min h hlt ⟨p-q, hp.sub (top_weight_component hp hp0 w).1, hsub, rfl⟩

/-- Evaluating a weighted homogeneous polynomial under weight-dependent dilation. -/
theorem eval_weighted_dilation {p : MvPolynomial ι ℝ} {w : ι → ℕ} {D : ℕ}
    (hw : p.IsWeightedHomogeneous w D) (s : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval (fun i => s ^ w i * x i) p = s ^ D * MvPolynomial.eval x p := by
  induction hw using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
  | monomial d c hd =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, mul_pow, ← pow_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have he : ∑ i ∈ d.support, w i * d i = D := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hd
    rw [he]
    ring

/-- The two dilations of a polynomial homogeneous for both the ordinary and weighted degrees. -/
theorem eval_bihomogeneous_dilation {p : MvPolynomial ι ℝ} {w : ι → ℕ} {m D : ℕ}
    (hm : p.IsHomogeneous m) (hw : p.IsWeightedHomogeneous w D) (r s : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval (fun i => r * s ^ w i * x i) p =
      r ^ m * s ^ D * MvPolynomial.eval x p := by
  have hr := eval_weighted_dilation (w := 1) hm r (fun i => s ^ w i * x i)
  simpa only [Pi.one_apply, pow_one, ← mul_assoc, eval_weighted_dilation hw s x] using hr

/-- With positive weights, deleting any active factor leaves at least `m-1` units of weight. -/
theorem active_weight_bound {p : MvPolynomial ι ℝ} {w : ι → ℕ} {m D : ℕ}
    (hm : p.IsHomogeneous m) (hw : p.IsWeightedHomogeneous w D) (hpos : ∀ i, 0 < w i)
    {d : ι →₀ ℕ} (hd : d ∈ p.support) {i : ι} (hi : i ∈ d.support) :
    m ≤ D ∧ w i + (m - 1) ≤ D := by
  classical
  have hle (t : ι →₀ ℕ) : Finsupp.weight (1 : ι → ℕ) t ≤ Finsupp.weight w t := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul, mul_one]
    exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (hpos j)
  have hcoeff := MvPolynomial.mem_support_iff.mp hd
  have hm' := hm hcoeff
  have hw' := hw hcoeff
  have hi' := Finsupp.mem_support_iff.mp hi
  have h₁ := Finsupp.weight_sub_single_add (w := (1 : ι → ℕ)) hi'
  have h₂ := Finsupp.weight_sub_single_add (w := w) hi'
  simp only [Pi.one_apply, hm', hw'] at h₁ h₂
  exact ⟨hm' ▸ hw' ▸ hle d, by have := hle (d - Finsupp.single i 1); omega⟩

end Marcinkiewicz
