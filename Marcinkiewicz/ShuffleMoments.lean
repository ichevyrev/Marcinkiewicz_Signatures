module

public import Marcinkiewicz.Grouplike
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! # Shuffle multiplicities and mixed coordinate moments

Expanding the coproduct counts interleavings with repetitions. This makes the
product of two integrable coordinates of a grouplike series integrable and
computes its expectation (Section 2, proof of Lemma 2).
-/

public section

namespace Marcinkiewicz

theorem length_shuffles {ι : Type*} (u v : List ι) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles.induct with
  | case1 v => simp [shuffles]
  | case2 a u => simp [shuffles]
  | case3 a u b v ih₁ ih₂ =>
    simp only [shuffles, List.length_append, List.length_map, ih₁, ih₂, List.length_cons]
    simp only [Nat.succ_add, Nat.add_succ, Nat.choose_succ_succ]

theorem length_of_mem_shuffles {ι : Type*} (u v : List ι) {w : List ι}
    (hw : w ∈ shuffles u v) : w.length = u.length + v.length := by
  induction u, v using shuffles.induct generalizing w with
  | case1 v =>
    obtain rfl : w = v := by simpa [shuffles] using hw
    simp
  | case2 a u =>
    obtain rfl : w = a :: u := by simpa [shuffles] using hw
    simp
  | case3 a u b v ih₁ ih₂ =>
    simp only [shuffles, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have he := ih₁ hx
      simp only [List.length_cons] at he ⊢
      omega
    · have he := ih₂ hx
      simp only [List.length_cons] at he ⊢
      omega

open MeasureTheory

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → List ι → ℝ}

private theorem integrable_word_sum (h : ∀ w, Integrable (fun ω => X ω w) μ)
    (l : List (List ι)) : Integrable (fun ω => (l.map (X ω)).sum) μ := by
  induction l with
  | nil => simp
  | cons w l ih => exact (h w).add ih

private theorem integral_word_sum (h : ∀ w, Integrable (fun ω => X ω w) μ)
    (l : List (List ι)) :
    ∫ ω, (l.map (X ω)).sum ∂μ = (l.map (fun w => ∫ ω, X ω w ∂μ)).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (h w) (integrable_word_sum h l), ih]

/-- Every mixed second moment exists under coefficientwise integrability. -/
theorem integrable_mul_coord (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (u v : List ι) :
    Integrable (fun ω => X ω u * X ω v) μ :=
  (integrable_word_sum h (shuffles u v)).congr (hg.mono fun _ hw => (hw.2 u v).symm)

/-- The mixed second moment equals the shuffle sum of expected coordinates. -/
theorem integral_mul_coord (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (u v : List ι) :
    ∫ ω, X ω u * X ω v ∂μ = ((shuffles u v).map (fun w => ∫ ω, X ω w ∂μ)).sum := by
  rw [← integral_word_sum h]
  exact integral_congr_ae (hg.mono fun _ hw => hw.2 u v)

theorem integrable_sq_coord (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (u : List ι) :
    Integrable (fun ω => X ω u ^ 2) μ := by
  simpa only [sq] using integrable_mul_coord hg h u u

/-- Scalar bound used before summing over the words of a homogeneous degree. -/
theorem integral_sq_coord_le (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (u : List ι) :
    ∫ ω, X ω u ^ 2 ∂μ ≤ ((shuffles u u).map (fun w => |∫ ω, X ω w ∂μ|)).sum := by
  rw [show (fun ω => X ω u ^ 2) = (fun ω => X ω u * X ω u) by funext; rw [sq],
    integral_mul_coord hg h]
  induction shuffles u u with
  | nil => simp
  | cons w l ih => exact add_le_add (le_abs_self _) ih

end Marcinkiewicz
