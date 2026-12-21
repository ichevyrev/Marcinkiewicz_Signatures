module

public import Marcinkiewicz.PolynomialEvaluation
public import Marcinkiewicz.MatrixAction
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Spectral symmetries of the two-sided matrix evaluation -/

public section

namespace Marcinkiewicz

open Module.End

attribute [local instance] LieRing.ofAssociativeRing

variable {V d ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- Taking the matrix adjoint sends an eigenmatrix to one for the conjugate eigenvalue. -/
theorem conj_mem_spectrum_tensorMatrixAction (N : V →ₗ[ℝ] Matrix d d ℂ)
    (A : TensorAlgebra ℝ V) {z : ℂ} (hz : z ∈ spectrum ℂ (tensorMatrixAction N A)) :
    star z ∈ spectrum ℂ (tensorMatrixAction N A) := by
  obtain ⟨T, hT⟩ := (HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  apply hasEigenvalue_iff_mem_spectrum.mp
  apply HasUnifEigenvector.hasUnifEigenvalue (x := T.conjTranspose)
  refine ⟨mem_eigenspace_iff.mpr ?_, fun h => hT.2 (Matrix.conjTranspose_eq_zero.mp h)⟩
  rw [← tensorMatrixAction_conjTranspose, hT.apply_eq_smul, Matrix.conjTranspose_smul]

/-- Dense real dilations of the superoperator avoid any prescribed countable set
of nonzero spectral differences (proof of Proposition 4). -/
theorem dense_tensorMatrixAction_nonresonance (b : Module.Basis ι ℝ V)
    (A : TensorAlgebra ℝ V) (hA : b.tensorAlgebra.repr A 1 = 0)
    (N : V →ₗ[ℝ] Matrix d d ℂ) (S : Set ℂ) (hS : S.Countable) (h0 : 0 ∉ S) :
    Dense {r : ℝ | ∀ δ ∈ S, ∀ z ∈ spectrum ℂ (tensorMatrixAction (r • N) A),
      z + δ ∉ spectrum ℂ (tensorMatrixAction (r • N) A)} := by
  classical
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (Matrix d d ℂ))
  let er := e.restrictScalars ℝ
  let M := er.toLinearMap.comp (matrixAction.toLinearMap.comp N)
  have he (r : ℝ) : TensorAlgebra.lift ℝ (r • M) = er.toAlgHom.comp (tensorMatrixAction (r • N)) := by
    apply TensorAlgebra.hom_ext
    ext1 v
    simp [M, tensorMatrixAction]
  have hs (r : ℝ) : spectrum ℂ (TensorAlgebra.lift ℝ (r • M) A) =
      spectrum ℂ (tensorMatrixAction (r • N) A) := by
    rw [he]
    exact AlgEquiv.spectrum_eq e _
  simpa only [hs] using dense_tensor_evaluation_nonresonance b A hA M S hS h0

end Marcinkiewicz
