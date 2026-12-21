module

public import Marcinkiewicz.TraceDualBounds
public import Marcinkiewicz.LeadingSymbol
import Mathlib.Data.List.FinRange

/-! # Symmetric substitution of a real polynomial into matrices -/

@[expose] public section

namespace Marcinkiewicz

open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {ι d : Type*} [Fintype d] [DecidableEq d]

/-- Substitute a matrix for each variable and symmetrise the product of every
monomial over its labelled permutations. -/
noncomputable def symmetrisedMatrixPolynomial (M : ι → Matrix d d ℂ) :
    MvPolynomial ι ℝ →ₗ[ℝ] Matrix d d ℂ :=
  symmetrisationMap (fun i => (⟨M i, trivial⟩ : (⊤ : LieSubalgebra ℝ (Matrix d d ℂ))))

theorem symmetrisedMatrixPolynomial_word [DecidableEq ι] (M : ι → Matrix d d ℂ) (w : List ι) :
    symmetrisedMatrixPolynomial M (MvPolynomial.monomial (w : Multiset ι).toFinsupp 1) =
      symmetrisedMatrixProduct M w := by
  rw [symmetrisedMatrixPolynomial, symmetrisationMap_word, symmetrisedProduct,
    symmetrisedMatrixProduct, List.length_map, ← List.map_permutations, List.map_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  clear ‹v ∈ w.permutations›
  induction v with
  | nil => rfl
  | cons i v ih =>
    exact congrArg (M i * ·) ih

/-- The order-independent monomial formula, with an arbitrary real coefficient. -/
theorem symmetrisedMatrixPolynomial_monomial (M : ι → Matrix d d ℂ) (m : ι →₀ ℕ) (c : ℝ) :
    symmetrisedMatrixPolynomial M (MvPolynomial.monomial m c) =
      c • symmetrisedMatrixProduct M m.toMultiset.toList := by
  classical
  have hm : MvPolynomial.monomial m c =
      c • MvPolynomial.monomial (m.toMultiset.toList : Multiset ι).toFinsupp 1 := by
    simp [MvPolynomial.smul_monomial]
  rw [hm, map_smul, symmetrisedMatrixPolynomial_word]

private theorem map_reverse_permutations (w : List ι) :
    (w.permutations.map List.reverse).Perm w.permutations := by
  have hn {α : Type} (v : List α) (h : v.Nodup) :
      (v.permutations.map List.reverse).Perm v.permutations := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_permutations _ h).map List.reverse_injective)
      (List.nodup_permutations _ h)).mpr
    intro x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_permutations.mpr ((List.reverse_perm y).trans (List.mem_permutations.mp hy))
    · intro hx
      exact List.mem_map.mpr ⟨x.reverse, List.mem_permutations.mpr
        ((List.reverse_perm x).trans (List.mem_permutations.mp hx)), List.reverse_reverse _⟩
  let v := List.finRange w.length
  have hp := (hn v (List.nodup_finRange _)).map (List.map w.get)
  have he : List.map w.get ∘ List.reverse = List.reverse ∘ List.map w.get := by
    funext l
    exact List.map_reverse
  rw [List.map_map, he, ← List.map_map, List.map_permutations] at hp
  simpa only [v, List.map_get_finRange] using hp

/-- Symmetric substitution is Hermitian when all generators are Hermitian. -/
theorem isHermitian_symmetrisedMatrixProduct (M : ι → Matrix d d ℂ)
    (hM : ∀ i, (M i).IsHermitian) (w : List ι) : (symmetrisedMatrixProduct M w).IsHermitian := by
  let P := fun u : List ι => (u.map M).prod
  have hs (v : List ι) : (P v).conjTranspose = P v.reverse := by
    simp only [P, Matrix.conjTranspose_list_prod, List.map_map, List.map_reverse]
    congr 2
    exact List.map_congr_left (fun i _ => (hM i).eq)
  change (symmetrisedMatrixProduct M w).conjTranspose = _
  rw [symmetrisedMatrixProduct, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_list_sum]
  congr 1
  rw [List.map_map]
  change ((w.permutations.map (fun v => (P v).conjTranspose)).sum) = _
  simp only [hs]
  simpa only [List.map_map, Function.comp_def] using ((map_reverse_permutations w).map P).sum_eq

theorem isHermitian_symmetrisedMatrixPolynomial (M : ι → Matrix d d ℂ)
    (hM : ∀ i, (M i).IsHermitian) (p : MvPolynomial ι ℝ) :
    (symmetrisedMatrixPolynomial M p).IsHermitian := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [symmetrisedMatrixPolynomial_monomial]
    exact (isHermitian_symmetrisedMatrixProduct M hM _).smul (star_trivial c)
  | add p q hp hq => rw [map_add]; exact hp.add hq

end Marcinkiewicz
