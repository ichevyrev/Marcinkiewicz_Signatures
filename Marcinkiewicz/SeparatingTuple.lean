module

public import Marcinkiewicz.CompactSeparation
public import Marcinkiewicz.HermitianMeasurement
public import Marcinkiewicz.BodyInterior
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # A separating tuple with symmetric one-site spectra

The truncated shifts are real skew matrices. On each Lie polynomial they
remain skew under transposition. Multiplication by -i after complexification
therefore gives Hermitian observables with skew transpose, the hypothesis
needed for the exact support norm.
-/

public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Topology

attribute [local instance] LieRing.ofAssociativeRing

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

private theorem real_lie_skew {d : Type*} [Fintype d] [DecidableEq d]
    (F : TensorAlgebra ℝ V →ₐ[ℝ] Matrix d d ℝ) (hf : ∀ v, (F (TensorAlgebra.ι ℝ v)).transpose = -F (TensorAlgebra.ι ℝ v))
    {H : TensorAlgebra ℝ V} (hH : H ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))) :
    (F H).transpose = -F H := by
  induction hH using LieSubalgebra.lieSpan_induction with
  | mem _ hv => obtain ⟨v, rfl⟩ := hv; exact hf v
  | zero => simp
  | add x y _ _ hx hy => simp [Matrix.transpose_add, hx, hy, add_comm]
  | smul a x _ hx => simp [Matrix.transpose_smul, hx]
  | lie x y _ _ hx hy =>
    change (F (x*y-y*x)).transpose = -F (x*y-y*x)
    simp [Matrix.transpose_sub, Matrix.transpose_mul, hx, hy]

private theorem complexify_skew {d : Type*} [Fintype d] [DecidableEq d] (M : Matrix d d ℝ)
    (hM : M.transpose = -M) :
    let Z := Complex.ofRealAm.mapMatrix M
    Z.conjTranspose = -Z ∧ Z.transpose = -Z ∧ ((-Complex.I) • Z).IsHermitian ∧
      ((-Complex.I) • Z).transpose = -((-Complex.I) • Z) := by
  intro Z
  have ht : Z.transpose = -Z := by
    ext i j
    have hij := congrFun (congrFun hM i) j
    change M j i = -M i j at hij
    change (M j i : ℂ) = -(M i j : ℂ)
    simp [hij]
  have hs : Z.conjTranspose = -Z := by
    ext i j
    have hij := congrFun (congrFun hM i) j
    change M j i = -M i j at hij
    change star (M j i : ℂ) = -(M i j : ℂ)
    simp [hij]
  refine ⟨hs, ht, ?_, ?_⟩
  · change ((-Complex.I) • Z).conjTranspose = _
    simp [Matrix.conjTranspose_smul, hs]
  · simp [Matrix.transpose_smul, ht]

/-- Every independent finite Lie-polynomial family admits a single skew generator
tuple whose Hermitian observables remain independent and have skew transpose. -/
theorem exists_separating_pure_imaginary_tuple [FiniteDimensional ℝ V] [Fintype ι]
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (hH : LinearIndependent ℝ H) :
    ∃ n : ℕ, 0 < n ∧ ∃ N : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ,
      (∀ v, (N v).conjTranspose = -N v) ∧
      (∀ v, (N v).transpose = -N v) ∧
      let X := fun i => (-Complex.I) • TensorAlgebra.lift ℝ N (H i)
      LinearIndependent ℝ X ∧ ∀ i, (X i).IsHermitian ∧ (X i).transpose = -X i := by
  classical
  let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
  let J : ι → TensorAlgebra ℝ V := fun i => H i
  have hJ : LinearIndependent ℝ J := hH.map' L.incl.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let E := Submodule.span ℝ (Set.range J)
  let : Module.Finite ℝ E := Module.Finite.span_of_finite ℝ (Set.finite_range J)
  obtain ⟨D, F, hF, hs⟩ := WordShifts.exists_skew_tensor_evaluation (Module.finBasis ℝ V) E
  let W := WordShifts.Word (Fin (Module.finrank ℝ V)) D
  let n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let r := Matrix.reindexAlgEquiv ℝ ℝ e
  let P := r.toAlgHom.comp F
  let G := Complex.ofRealAm.mapMatrix.comp P
  let N := G.toLinearMap.comp (TensorAlgebra.ι ℝ)
  have he : TensorAlgebra.lift ℝ N = G := TensorAlgebra.hom_ext (by ext v; simp [N])
  have hs' (v : V) : (P (TensorAlgebra.ι ℝ v)).transpose = -P (TensorAlgebra.ι ℝ v) := by
    ext i j
    exact congrFun (congrFun (hs v) (e.symm i)) (e.symm j)
  refine ⟨n, Fintype.card_pos_iff.mpr ⟨(⟨[], Nat.zero_le _⟩ : W)⟩, N, fun v =>
    (complexify_skew _ (hs' v)).1, fun v => (complexify_skew _ (hs' v)).2.1, ?_⟩
  dsimp only
  rw [he]
  refine ⟨?_, fun i => (complexify_skew _ (real_lie_skew P hs' (H i).property)).2.2⟩
  have hG : LinearIndependent ℝ (fun i => G (J i)) := hJ.map_injOn G.toLinearMap fun x hx y hy h =>
    hF hx hy (r.injective (Matrix.map_injective Complex.ofReal_injective h))
  let S := (LinearMap.lsmul ℂ (Matrix (Fin n) (Fin n) ℂ) (-Complex.I)).restrictScalars ℝ
  exact hG.map' S (LinearMap.ker_eq_bot.mpr (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)))

private theorem im_eq_zero_of_skew {d : Type*} (Z : Matrix d d ℂ)
    (hs : Z.conjTranspose = -Z) (ht : Z.transpose = -Z) (i j : d) : (Z i j).im = 0 := by
  have h := congrFun (congrFun (hs.trans ht.symm) j) i
  change star (Z i j) = Z i j at h
  have h' := congrArg Complex.im h
  change -(Z i j).im = (Z i j).im at h'
  linarith

/-- The two skew identities recover a real skew generator map whose
complexified evaluation agrees on the whole tensor algebra. -/
theorem exists_real_skew_evaluation {d : Type*} [Fintype d] [DecidableEq d]
    (N : V →ₗ[ℝ] Matrix d d ℂ) (hs : ∀ v, (N v).conjTranspose = -N v)
    (ht : ∀ v, (N v).transpose = -N v) :
    ∃ F : V →ₗ[ℝ] Matrix d d ℝ, (∀ v, (F v).transpose = -F v) ∧
      Complex.ofRealAm.mapMatrix.comp (TensorAlgebra.lift ℝ F) = TensorAlgebra.lift ℝ N := by
  let F : V →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun v i j => (N v i j).re
      map_add' := by intro x y; ext i j; simp; rfl
      map_smul' := by intro r x; ext i j; simp; rfl }
  refine ⟨F, ?_, ?_⟩
  · intro v
    ext i j
    have h := congrFun (congrFun (ht v) i) j
    change N v j i = -N v i j at h
    change (N v j i).re = -(N v i j).re
    simp [h]
  · apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change Complex.ofRealAm.mapMatrix (TensorAlgebra.lift ℝ F (TensorAlgebra.ι ℝ v)) =
      TensorAlgebra.lift ℝ N (TensorAlgebra.ι ℝ v)
    rw [TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
    apply Matrix.ext
    intro i j
    change ((N v i j).re : ℂ) = N v i j
    exact Complex.ext rfl (im_eq_zero_of_skew _ (hs v) (ht v) i j).symm

/-- Lemma 9 (separation by skew shifts). One real skew evaluation separates
the entire Lie family, including inhomogeneous Lie polynomials. -/
theorem exists_separating_real_tuple [FiniteDimensional ℝ V] [Fintype ι]
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (hi : LinearIndependent ℝ H) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (_ : Nonempty d)
      (F : V →ₗ[ℝ] Matrix d d ℝ), (∀ v, (F v).transpose = -F v) ∧
      let G := Complex.ofRealAm.mapMatrix.comp (TensorAlgebra.lift ℝ F)
      let Y := fun i => (-Complex.I) • G (H i)
      let K := stateCoords Y '' densityMatrices d
      (∀ i, (Y i).IsHermitian) ∧ LinearIndependent ℝ Y ∧
      (∀ x ∈ K, -x ∈ K) ∧ K ∈ 𝓝 0 := by
  obtain ⟨k, hk, N, hs, ht, hlin, hY⟩ := exists_separating_pure_imaginary_tuple H hi
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  obtain ⟨F, hf, he⟩ := exists_real_skew_evaluation N hs ht
  refine ⟨Fin k, inferInstance, inferInstance, inferInstance, F, hf, ?_⟩
  rw [he]
  have h0 := stateCoords_image_mem_nhds_zero _ hlin (fun i => (hY i).1) (fun i => (hY i).2)
  have hsymm := symmetric_independent_of_interior _ (fun i => (hY i).1) (fun i => (hY i).2) h0
  exact ⟨fun i => (hY i).1, hlin, hsymm.1, h0⟩

end Marcinkiewicz.FiniteCutoff
