module

public import Marcinkiewicz.Separation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Separating compact Lie evaluations

For the concrete free Lie algebra inside the real tensor algebra, a single
finite-dimensional skew-Hermitian representation separates any prescribed
finite-dimensional subspace (Lemma 9). The proof uses the
truncated word shifts of `Marcinkiewicz.WordShifts`: their top-degree matrix
entries detect word coefficients. The shifts are already real skew matrices,
so entrywise inclusion in the complex matrices gives a compact evaluation.
-/

@[expose] public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

/-- The real Lie subalgebra `𝔲(n)` of complex skew-Hermitian matrices. -/
def skewHermitianLie (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  __ := skewAdjoint.submodule ℝ _
  lie_mem' {x y} hx hy := by
    change star x = -x at hx
    change star y = -y at hy
    change star (x * y - y * x) = -(x * y - y * x)
    simp [star_sub, star_mul, hx, hy]

@[simp] theorem mem_skewHermitianLie {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) :
    x ∈ skewHermitianLie n ↔ x.conjTranspose = -x := Iff.rfl

/-- Entrywise inclusion of a real skew matrix gives a complex skew-Hermitian matrix. -/
private theorem complexification_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.transpose = -M) :
    (Complex.ofRealAm.mapMatrix M).conjTranspose = -Complex.ofRealAm.mapMatrix M := by
  ext i j
  change star ((M j i : ℝ) : ℂ) = -((M i j : ℝ) : ℂ)
  have hij := congrFun (congrFun hM i) j
  change M j i = -M i j at hij
  simp [hij]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A single Lie representation into `𝔲(n)` is injective on the given finite-dimensional
subspace of Lie polynomials, with no external choice of basis or matrix size. -/
theorem exists_injOn_skewHermitian_lieHom
    (E : Submodule ℝ (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))))
    [Module.Finite ℝ E] :
    ∃ n : ℕ, 0 < n ∧ ∃ F : (LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V)
      (Set.range (TensorAlgebra.ι ℝ))) →ₗ⁅ℝ⁆ skewHermitianLie n, Set.InjOn F E := by
  classical
  let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
  obtain ⟨D, F, hF, hskew⟩ := WordShifts.exists_skew_tensor_evaluation
    (Module.finBasis ℝ V) (E.map L.incl.toLinearMap)
  let W := WordShifts.Word (Fin (Module.finrank ℝ V)) D
  let n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let r := Matrix.reindexAlgEquiv ℝ ℝ e
  let c : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    Complex.ofRealAm.mapMatrix
  let G := (c.comp (r.toAlgHom.comp F)).toLieHom
  have hL : L ≤ (skewHermitianLie n).comap G := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨v, rfl⟩
    apply complexification_mem
    ext i j
    exact congrFun (congrFun (hskew v) (e.symm i)) (e.symm j)
  let G' := G.comp L.incl
  let Φ : L →ₗ⁅ℝ⁆ skewHermitianLie n :=
    { G'.toLinearMap.codRestrict (skewHermitianLie n).toSubmodule (fun x => hL x.property) with
      map_lie' := fun {x y} => Subtype.ext (G'.map_lie x y) }
  refine ⟨n, Fintype.card_pos_iff.mpr ⟨(⟨[], Nat.zero_le _⟩ : W)⟩, Φ, ?_⟩
  intro x hx y hy he
  have he' : ((r (F x)).map ((↑) : ℝ → ℂ)) = ((r (F y)).map ((↑) : ℝ → ℂ)) :=
    congrArg Subtype.val he
  exact Subtype.ext (hF ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    (r.injective (Matrix.map_injective Complex.ofReal_injective he')))

end Marcinkiewicz
