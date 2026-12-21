module

public import Marcinkiewicz.Shuffles
import Mathlib.Data.List.Count

/-! # Coefficients of the primitive-generator coproduct

Each occurrence of a letter goes independently to the left or right factor.
Counting occurrences gives the same multiplicities used in the shuffle identity.
-/

public section

namespace Marcinkiewicz

/-- Expand the coproduct of a monomial by assigning each letter to the left
or right tensor factor, in order. -/
@[expose] def unshuffles {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | a :: w => (unshuffles w).map (fun p => (a :: p.1, p.2)) ++
      (unshuffles w).map (fun p => (p.1, a :: p.2))

private theorem count_map_miss {α β : Type*} [BEq β] [LawfulBEq β] (l : List α) (f : α → β) (y : β)
    (h : ∀ x, f x ≠ y) : (l.map f).count y = 0 := by
  apply List.count_eq_zero.mpr
  simpa using fun x _ => h x

private theorem count_map_cons {ι : Type*} [DecidableEq ι] (a b : ι) (w : List ι) (l : List (List ι)) :
    (l.map (a :: ·)).count (b :: w) = if a = b then l.count w else 0 := by
  split_ifs with h
  · subst b
    exact List.count_map_of_injective l _ (fun _ _ h => List.cons.inj h |>.2) _
  · apply count_map_miss
    simp [h]

private theorem count_map_left {ι : Type*} [DecidableEq ι] (a b : ι) (u v : List ι)
    (l : List (List ι × List ι)) :
    (l.map fun p => (a :: p.1, p.2)).count (b :: u, v) =
    if a = b then l.count (u, v) else 0 := by
  split_ifs with h
  · subst b
    exact List.count_map_of_injective l (fun p => (a :: p.1, p.2)) (by intro x y; cases x; cases y; simp) (u, v)
  · apply count_map_miss
    simp [h]

private theorem count_map_right {ι : Type*} [DecidableEq ι] (a b : ι) (u v : List ι)
    (l : List (List ι × List ι)) :
    (l.map fun p => (p.1, a :: p.2)).count (u, b :: v) =
    if a = b then l.count (u, v) else 0 := by
  split_ifs with h
  · subst b
    exact List.count_map_of_injective l (fun p => (p.1, a :: p.2)) (by intro x y; cases x; cases y; simp) (u, v)
  · apply count_map_miss
    simp [h]

private theorem count_cons_nil {ι : Type*} [DecidableEq ι] (a : ι) (l : List (List ι)) :
    (l.map (a :: ·)).count [] = 0 := by apply count_map_miss; simp

private theorem count_left_nil {ι : Type*} [DecidableEq ι] (a : ι) (v : List ι)
    (l : List (List ι × List ι)) :
    (l.map fun p => (a :: p.1, p.2)).count ([], v) = 0 := by apply count_map_miss; simp

private theorem count_right_nil {ι : Type*} [DecidableEq ι] (a : ι) (u : List ι)
    (l : List (List ι × List ι)) :
    (l.map fun p => (p.1, a :: p.2)).count (u, []) = 0 := by apply count_map_miss; simp

/-- The multiplicity of a word in a shuffle equals the coefficient of the
corresponding word pair in its tensor-algebra coproduct. -/
theorem count_shuffles {ι : Type*} [DecidableEq ι] (u v w : List ι) :
    (shuffles u v).count w = (unshuffles w).count (u, v) := by
  induction w generalizing u v with
  | nil =>
    cases u <;> cases v <;> simp [shuffles, unshuffles, List.count_append,
      count_cons_nil]
  | cons a w ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [shuffles, unshuffles, count_left_nil, count_right_nil]
      | cons c v =>
        simp only [shuffles, unshuffles, List.count_append, count_map_right,
          count_left_nil, Nat.zero_add]
        rw [← ih, shuffles]
        by_cases h : a = c
        · subst c; simp [List.count_cons]
        · simp [h, Ne.symm h]
    | cons b u =>
      cases v with
      | nil =>
        simp only [shuffles, unshuffles, List.count_append, count_map_left,
          count_right_nil, Nat.add_zero]
        rw [← ih]
        have right_empty (t : List ι) : shuffles t [] = [t] := by cases t <;> simp [shuffles]
        rw [right_empty]
        by_cases h : a = b
        · subst b; simp [List.count_cons]
        · simp [h, Ne.symm h]
      | cons c v =>
        simp only [shuffles, unshuffles, List.count_append, count_map_left,
          count_map_right, count_map_cons, ih]
        simp only [eq_comm]

end Marcinkiewicz
