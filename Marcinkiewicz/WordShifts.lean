module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finset.Max

/-!
# Truncated skew shifts on words

The matrix for a letter prepends it to a word, and subtracts the transpose
of that operation. Acting on the empty word with a product of `k` shifts
recovers the product word at level `k`: a deletion would lower the final
length by two. This yields finite skew matrix evaluations separating word
polynomials of bounded degree (Lemma 9).
-/

@[expose] public section

namespace Marcinkiewicz.WordShifts

/-- The basis of the truncated word space, including the empty word. -/
abbrev Word (ι : Type*) (D : ℕ) := {w : List ι // w.length ≤ D}

noncomputable instance {ι : Type*} [Finite ι] {D : ℕ} : Fintype (Word ι D) :=
  (List.finite_length_le ι D).fintype

variable {ι : Type*} [DecidableEq ι] {D : ℕ}

/-- The creation matrix truncated at length `D`. -/
def creation (D : ℕ) (i : ι) : Matrix (Word ι D) (Word ι D) ℝ :=
  Matrix.of fun u v => if u.val = i :: v.val then 1 else 0

/-- The real skew-symmetric generator for a letter. -/
def shift (D : ℕ) (i : ι) := creation D i - (creation D i).transpose

theorem transpose_shift (i : ι) : (shift D i).transpose = -shift D i := by
  simp [shift]

variable [Finite ι]

/-- Above or at the length of the input word, the empty column of its
matrix evaluation equals the coordinate vector of the input word. -/
theorem prod_shift_apply_empty (w : List ι) (u : Word ι D) (h : w.length ≤ u.val.length) :
    ((w.map (shift D)).prod) u ⟨[], Nat.zero_le _⟩ = if u.val = w then 1 else 0 := by
  induction w generalizing u with
  | nil => simp [Matrix.one_apply, Subtype.ext_iff]
  | cons i w ih =>
    let t : Word ι D := ⟨w, by have := u.property; simp only [List.length_cons] at h; omega⟩
    simp only [List.length_cons] at h
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_eq_single t]
    · have hback : t.val ≠ i :: u.val := by
        intro e
        have he := congrArg List.length e
        simp only [t, List.length_cons] at he
        omega
      have ht : w.length ≤ t.val.length := le_rfl
      simp [shift, creation, hback, ih t ht, t]
    · intro v _ hv
      have hne : v.val ≠ w := fun e => hv (Subtype.ext e)
      by_cases hfront : u.val = i :: v.val
      · have hvlen : w.length ≤ v.val.length := by simpa [hfront] using h
        simp [ih v hvlen, hne]
      · by_cases hback : v.val = i :: u.val
        · have hvlen : w.length ≤ v.val.length := by rw [hback, List.length_cons]; omega
          simp [ih v hvlen, hne]
        · simp [shift, creation, hfront, hback]
    · simp

/-- Evaluation of a word polynomial at the truncated skew generators. -/
noncomputable def evaluation (D : ℕ) : MonoidAlgebra ℝ (FreeMonoid ι) →ₐ[ℝ]
    Matrix (Word ι D) (Word ι D) ℝ :=
  MonoidAlgebra.lift ℝ _ _ (FreeMonoid.lift (shift D))

@[simp] theorem evaluation_generator (i : ι) :
    evaluation D (MonoidAlgebra.of ℝ (FreeMonoid ι) (FreeMonoid.of i)) = shift D i := by
  simp [evaluation]

/-- The empty column records every coefficient in the top homogeneous component. -/
theorem evaluation_apply_empty (P : MonoidAlgebra ℝ (FreeMonoid ι)) (u : Word ι D)
    (hu : ∀ w ∈ P.coeff.support, w.toList.length ≤ u.val.length) :
    evaluation D P u ⟨[], Nat.zero_le _⟩ = P.coeff (FreeMonoid.ofList u.val) := by
  rw [evaluation, MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, FreeMonoid.lift_apply]
  rw [Finset.sum_eq_single (FreeMonoid.ofList u.val)]
  · change P.coeff (FreeMonoid.ofList u.val) * ((u.val.map (shift D)).prod) u ⟨[], _⟩ = _
    simp [prod_shift_apply_empty u.val u le_rfl]
  · intro w hw hne
    have hne' : u.val ≠ w.toList := fun e => hne (FreeMonoid.toList.injective e.symm)
    simp [prod_shift_apply_empty w.toList u (hu w hw), hne']
  · intro hw
    simp [Finsupp.notMem_support_iff.mp hw]

/-- Nonzero polynomials whose terms have degree at most `D` survive evaluation. -/
theorem evaluation_ne_zero (P : MonoidAlgebra ℝ (FreeMonoid ι))
    (hdeg : ∀ w ∈ P.coeff.support, w.toList.length ≤ D) (hP : P ≠ 0) :
    evaluation D P ≠ 0 := by
  have hnonempty : P.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun e => hP (MonoidAlgebra.coeff_eq_zero.mp e))
  obtain ⟨w, hw, hmax⟩ := P.coeff.support.exists_max_image (fun w => w.toList.length) hnonempty
  intro hzero
  have h := evaluation_apply_empty P (⟨w.toList, hdeg w hw⟩ : Word ι D) hmax
  rw [hzero] at h
  exact Finsupp.mem_support_iff.mp hw h.symm

/-- A single finite tuple of real skew matrices separates *all* word polynomials
of a fixed bounded degree. -/
theorem injOn_evaluation (D : ℕ) : Set.InjOn (evaluation (ι := ι) D)
    {P | ∀ w ∈ P.coeff.support, w.toList.length ≤ D} := by
  intro P hP Q hQ he
  by_contra hne
  apply evaluation_ne_zero (D := D) (P - Q) _ (sub_ne_zero.mpr hne)
  · rw [map_sub, he, sub_self]
  · intro w hw
    by_contra hlen
    have hp : w ∉ P.coeff.support := fun h => hlen (hP w h)
    have hq : w ∉ Q.coeff.support := fun h => hlen (hQ w h)
    apply Finsupp.mem_support_iff.mp hw
    simp [Finsupp.notMem_support_iff.mp hp, Finsupp.notMem_support_iff.mp hq]

end Marcinkiewicz.WordShifts
