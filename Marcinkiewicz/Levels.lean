module

public import Marcinkiewicz.ShuffleMoments
public import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Vector.Basic

/-! # The homogeneous coefficient norm and its second moment -/

public section

namespace Marcinkiewicz

open MeasureTheory

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → List ι → ℝ}

/-- Word-basis coefficient ℓ¹ norm on a single homogeneous level. -/
@[expose] noncomputable def levelNorm (x : List ι → ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, |x (List.ofFn w)|

theorem levelNorm_eq_tsum (x : List ι → ℝ) (n : ℕ) :
    levelNorm x n = ∑' w : { w : List ι // w.length = n }, |x w.val| := by
  let e := (Equiv.vectorEquivFin ι n).symm
  have he := e.tsum_eq (fun w : List.Vector ι n => |x w.toList|)
  change (∑' u : Fin n → ι, |x (List.Vector.ofFn u).toList|) =
    ∑' w : { w : List ι // w.length = n }, |x w.val| at he
  rw [tsum_fintype] at he
  simpa only [List.Vector.toList_ofFn, levelNorm] using he

theorem abs_coord_le_levelNorm (x : List ι → ℝ) (w : List ι) :
    |x w| ≤ levelNorm x w.length := by
  simpa only [levelNorm, List.ofFn_get] using
    Finset.single_le_sum (f := fun u : Fin w.length → ι => |x (List.ofFn u)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ w.get)

theorem integral_sq_coord_le_choose_mul (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (u : List ι) :
    ∫ ω, X ω u ^ 2 ∂μ ≤ ((u.length + u.length).choose u.length : ℝ) *
      levelNorm (fun w => ∫ ω, X ω w ∂μ) (u.length + u.length) := by
  apply (integral_sq_coord_le hg h u).trans
  let m := fun w => ∫ ω, X ω w ∂μ
  have bound : ∀ a ∈ (shuffles u u).map (fun w => |m w|), a ≤ levelNorm m (u.length + u.length) := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    simpa only [← length_of_mem_shuffles u u hw] using abs_coord_le_levelNorm m w
  simpa only [List.length_map, length_shuffles, nsmul_eq_mul] using
    List.sum_le_length_nsmul _ _ bound

theorem sq_levelNorm_le (x : List ι → ℝ) (n : ℕ) :
    levelNorm x n ^ 2 ≤ (Fintype.card ι : ℝ)^n * ∑ w : Fin n → ι, x (List.ofFn w) ^ 2 := by
  simpa [levelNorm, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w : Fin n → ι => |x (List.ofFn w)|))

theorem integrable_sq_levelNorm (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (n : ℕ) :
    Integrable (fun ω => levelNorm (X ω) n ^ 2) μ := by
  have hi := integrable_finsetSum (μ := μ) (Finset.univ : Finset (Fin n → ι))
    (fun w _ => integrable_sq_coord hg h (List.ofFn w))
  have hm : AEStronglyMeasurable (fun ω => levelNorm (X ω) n) μ :=
    (integrable_finsetSum (Finset.univ : Finset (Fin n → ι))
      fun w _ => (h (List.ofFn w)).abs).aestronglyMeasurable
  apply (hi.const_mul ((Fintype.card ι : ℝ)^n)).mono_nonneg (hm.pow 2)
  · exact ae_of_all _ fun ω => sq_nonneg _
  · exact ae_of_all _ fun ω => sq_levelNorm_le _ _

/-- Homogeneous second-moment bound of the matrix integrability lemma,
including the exact central binomial factor. -/
theorem integral_sq_levelNorm_le (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (n : ℕ) :
    ∫ ω, levelNorm (X ω) n ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) ^ (n + n) * ((n + n).choose n : ℝ) *
        levelNorm (fun w => ∫ ω, X ω w ∂μ) (n + n) := by
  let m := fun w => ∫ ω, X ω w ∂μ
  have hsq := fun w : Fin n → ι => integrable_sq_coord hg h (List.ofFn w)
  have hi := integrable_finsetSum (μ := μ) (Finset.univ : Finset (Fin n → ι)) (fun w _ => hsq w)
  calc
    _ ≤ ∫ ω, (Fintype.card ι : ℝ)^n * ∑ w : Fin n → ι, X ω (List.ofFn w) ^ 2 ∂μ :=
      integral_mono (integrable_sq_levelNorm hg h n) (hi.const_mul _) (fun ω => sq_levelNorm_le _ _)
    _ = (Fintype.card ι : ℝ)^n * ∑ w : Fin n → ι, ∫ ω, X ω (List.ofFn w)^2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun w _ => hsq w)]
    _ ≤ (Fintype.card ι : ℝ)^n * ∑ _w : Fin n → ι, ((n+n).choose n : ℝ) * levelNorm m (n+n) := by
      gcongr with w
      simpa only [List.length_ofFn] using integral_sq_coord_le_choose_mul hg h (List.ofFn w)
    _ = _ := by simp [m, pow_add]; ring

end Marcinkiewicz
