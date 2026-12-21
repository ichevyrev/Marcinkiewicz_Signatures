module

public import Marcinkiewicz.WordShifts
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A common separating evaluation for a finite-dimensional tensor space

Truncated skew shifts separate tensors of bounded degree. A finite-dimensional
subspace has one common degree bound, found from the supports of a finite
set of generators.
-/

public section

namespace Marcinkiewicz.WordShifts

theorem exists_degree_bound {ι : Type*} (E : Submodule ℝ (MonoidAlgebra ℝ (FreeMonoid ι)))
    [Module.Finite ℝ E] :
    ∃ D : ℕ, ∀ P ∈ E, ∀ w ∈ P.coeff.support, w.toList.length ≤ D := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℝ E)
  let deg (P : MonoidAlgebra ℝ (FreeMonoid ι)) := P.coeff.support.sup (fun w => w.toList.length)
  let D := s.sup deg
  refine ⟨D, ?_⟩
  intro P hP
  rw [← hs] at hP
  have vanish : ∀ w : FreeMonoid ι, D < w.toList.length → P.coeff w = 0 := by
    induction hP using Submodule.span_induction with
    | mem Q hQ =>
      intro w hw
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      exact hw.not_ge ((Finset.le_sup hmem).trans (Finset.le_sup (f := deg) hQ) :
        w.toList.length ≤ D)
    | zero => simp
    | add x y _ _ hx hy =>
      intro w hw
      simp [MonoidAlgebra.coeff_add, hx w hw, hy w hw]
    | smul a x _ hx =>
      intro w hw
      simp [hx w hw]
  intro w hw
  exact le_of_not_gt (fun h => Finsupp.mem_support_iff.mp hw (vanish w h))

/-- The same finite tuple of skew matrices separates every pair of elements of E. -/
theorem exists_injOn_evaluation {ι : Type*} [Finite ι] [DecidableEq ι]
    (E : Submodule ℝ (MonoidAlgebra ℝ (FreeMonoid ι))) [Module.Finite ℝ E] :
    ∃ D : ℕ, Set.InjOn (evaluation (ι := ι) D) E := by
  obtain ⟨D, hD⟩ := exists_degree_bound E
  exact ⟨D, (injOn_evaluation D).mono fun P hP => hD P hP⟩

/-- A finite real tensor subspace admits one separating evaluation for which
every vector in the generating space is represented by a skew matrix. -/
theorem exists_skew_tensor_evaluation {V ι : Type*}
    [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (E : Submodule ℝ (TensorAlgebra ℝ V)) [Module.Finite ℝ E] :
    ∃ (D : ℕ) (F : TensorAlgebra ℝ V →ₐ[ℝ] Matrix (Word ι D) (Word ι D) ℝ),
      Set.InjOn F E ∧ ∀ v, (F (TensorAlgebra.ι ℝ v)).transpose = -F (TensorAlgebra.ι ℝ v) := by
  classical
  let e := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  obtain ⟨D, hD⟩ := exists_injOn_evaluation (E.map e.toLinearMap)
  let F := (evaluation (ι := ι) D).comp e.toAlgHom
  refine ⟨D, F, ?_, ?_⟩
  · intro x hx y hy he
    exact e.injective (hD ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ he)
  · intro v
    have basis_skew (i : ι) : (F (TensorAlgebra.ι ℝ (b i))).transpose = -F (TensorAlgebra.ι ℝ (b i)) := by
      have hgen : evaluation D (MonoidAlgebra.single (FreeMonoid.of i) 1) = shift D i :=
        evaluation_generator i
      simpa [F, e, FreeAlgebra.equivMonoidAlgebraFreeMonoid, hgen] using (transpose_shift (D := D) i)
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul, Matrix.transpose_sum, Matrix.transpose_smul, basis_skew,
      smul_neg, Finset.sum_neg_distrib]

end Marcinkiewicz.WordShifts
