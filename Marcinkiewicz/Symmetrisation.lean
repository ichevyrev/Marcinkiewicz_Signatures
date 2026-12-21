module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Permutation
import Mathlib.LinearAlgebra.Quotient.Defs

/-! # Symmetrisation in the Lie filtration

Interchanging adjacent Lie factors replaces their product by the same product
in the opposite order plus a term with one fewer factor. Averaging the
result over permutations gives the symmetrised word in its leading
filtration degree. Repetitions occur with their full permutation multiplicity.
-/

@[expose] public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] {L : LieSubalgebra ℝ A}

/-- The ordered associative product of a list of Lie factors. -/
def lieWordProduct (w : List L) : A := (w.map (fun x => (x : A))).prod

/-- The average of the ordered products over all `k!` permutations of the factors. -/
noncomputable def symmetrisedProduct (w : List L) : A :=
  (w.length.factorial : ℝ)⁻¹ • (w.permutations.map lieWordProduct).sum

private theorem factor_mem (x : L) : (x : A) ∈ (1 ⊔ L.toSubmodule : Submodule ℝ A) :=
  (le_sup_right : L.toSubmodule ≤ 1 ⊔ L.toSubmodule) x.property

theorem lieWordProduct_mem (w : List L) :
    lieWordProduct w ∈ (1 ⊔ L.toSubmodule) ^ w.length := by
  induction w with
  | nil => exact Submodule.one_le.mp (by simp)
  | cons x w ih =>
    rw [List.length_cons, pow_succ']
    exact Submodule.mul_mem_mul (factor_mem x) ih

/-- Permuting a word changes it by terms with at least one fewer Lie factor. -/
theorem lieWordProduct_sub_mem_of_perm {u v : List L} (h : u.Perm v) :
    lieWordProduct u - lieWordProduct v ∈ (1 ⊔ L.toSubmodule) ^ (u.length - 1) := by
  induction h with
  | nil => simp
  | @cons a u v h ih =>
    cases u with
    | nil =>
      have hv : v = [] := List.length_eq_zero_iff.mp h.length_eq.symm
      subst v
      simp
    | cons b t =>
      change (a : A) * lieWordProduct (b :: t) - a * lieWordProduct v ∈ _
      rw [← mul_sub]
      simpa only [List.length_cons, Nat.add_sub_cancel, pow_succ'] using
        Submodule.mul_mem_mul (factor_mem a) ih
  | swap a b t =>
    change (b : A) * (a * lieWordProduct t) - a * (b * lieWordProduct t) ∈ _
    rw [← mul_assoc, ← mul_assoc, ← sub_mul]
    have hbr : (b : A) * a - a * b ∈ 1 ⊔ L.toSubmodule :=
      (le_sup_right : L.toSubmodule ≤ 1 ⊔ L.toSubmodule) (L.lie_mem b.property a.property)
    simpa only [List.length_cons, Nat.add_sub_cancel, pow_succ'] using
      Submodule.mul_mem_mul hbr (lieWordProduct_mem t)
  | @trans u v w huv hvw ih₁ ih₂ =>
    rw [← huv.length_eq] at ih₂
    simpa only [sub_add_sub_cancel] using Submodule.add_mem _ ih₁ ih₂

/-- A word and its permutation average agree modulo the previous filtration step. -/
theorem lieWordProduct_sub_symmetrisedProduct_mem (w : List L) :
    lieWordProduct w - symmetrisedProduct w ∈ (1 ⊔ L.toSubmodule) ^ (w.length - 1) := by
  let P := (1 ⊔ L.toSubmodule) ^ (w.length - 1)
  apply (Submodule.Quotient.eq P).mp
  change P.mkQ (lieWordProduct w) = P.mkQ (symmetrisedProduct w)
  rw [symmetrisedProduct, map_smul, map_list_sum, List.map_map]
  have heq : w.permutations.map (P.mkQ ∘ lieWordProduct) =
      w.permutations.map (fun _ => P.mkQ (lieWordProduct w)) := by
    apply List.map_congr_left
    intro v hv
    exact ((Submodule.Quotient.eq P).mpr
      (lieWordProduct_sub_mem_of_perm (List.perm_of_mem_permutations hv).symm)).symm
  rw [heq]
  simp only [List.map_const', List.sum_replicate, List.length_permutations]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Nat.factorial_ne_zero _

theorem symmetrisedProduct_mem (w : List L) :
    symmetrisedProduct w ∈ (1 ⊔ L.toSubmodule) ^ w.length := by
  have h := pow_le_pow_right' (le_sup_left : 1 ≤ 1 ⊔ L.toSubmodule)
    (Nat.sub_le w.length 1) (lieWordProduct_sub_symmetrisedProduct_mem w)
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ (lieWordProduct_mem w) h

/-- Products of at most `k` Lie factors span the `k`th filtration step. -/
theorem span_lieWordProduct_eq_filtration (L : LieSubalgebra ℝ A) (k : ℕ) :
    Submodule.span ℝ (lieWordProduct '' {w : List L | w.length ≤ k}) =
      (1 ⊔ L.toSubmodule) ^ k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact pow_le_pow_right' (le_sup_left : 1 ≤ 1 ⊔ L.toSubmodule) hw (lieWordProduct_mem w)
  · induction k with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨[], Nat.le_refl 0, rfl⟩
    | succ k ih =>
      rw [pow_succ', Submodule.sup_mul, one_mul, sup_le_iff]
      have hmono : Submodule.span ℝ (lieWordProduct '' {w : List L | w.length ≤ k}) ≤
          Submodule.span ℝ (lieWordProduct '' {w : List L | w.length ≤ k+1}) :=
        Submodule.span_mono (Set.image_mono fun _ hw => Nat.le_succ_of_le hw)
      refine ⟨ih.trans hmono, Submodule.mul_le.mpr ?_⟩
      intro x hx y hy
      have hy' := ih hy
      clear hy
      induction hy' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        exact Submodule.subset_span ⟨(⟨x, hx⟩ : L) :: w, Nat.succ_le_succ hw, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => simpa only [mul_add] using Submodule.add_mem _ ha hb
      | smul r a _ ha => simpa only [mul_smul_comm] using Submodule.smul_mem _ r ha

/-- The PBW filtration is spanned by fully symmetrised words through each degree. -/
theorem span_symmetrisedProduct_eq_filtration (L : LieSubalgebra ℝ A) (k : ℕ) :
    Submodule.span ℝ (symmetrisedProduct '' {w : List L | w.length ≤ k}) =
      (1 ⊔ L.toSubmodule) ^ k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact pow_le_pow_right' (le_sup_left : 1 ≤ 1 ⊔ L.toSubmodule) hw (symmetrisedProduct_mem w)
  · induction k with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      apply Submodule.subset_span
      exact ⟨[], Nat.le_refl 0, by simp [symmetrisedProduct, lieWordProduct]⟩
    | succ k ih =>
      rw [← span_lieWordProduct_eq_filtration, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      have hl : w.length - 1 ≤ k := Nat.sub_le_of_le_add hw
      have hd := ih (pow_le_pow_right' (le_sup_left : 1 ≤ 1 ⊔ L.toSubmodule) hl
        (lieWordProduct_sub_symmetrisedProduct_mem w))
      have hmono : Submodule.span ℝ (symmetrisedProduct '' {w : List L | w.length ≤ k}) ≤
          Submodule.span ℝ (symmetrisedProduct '' {w : List L | w.length ≤ k+1}) :=
        Submodule.span_mono (Set.image_mono fun _ hv => Nat.le_succ_of_le hv)
      have hs : symmetrisedProduct w ∈ Submodule.span ℝ
          (symmetrisedProduct '' {v : List L | v.length ≤ k+1}) := Submodule.subset_span ⟨w, hw, rfl⟩
      change lieWordProduct w ∈ Submodule.span ℝ
        (symmetrisedProduct '' {v : List L | v.length ≤ k+1})
      simpa only [sub_add_cancel] using Submodule.add_mem _ (hmono hd) hs

end Marcinkiewicz
