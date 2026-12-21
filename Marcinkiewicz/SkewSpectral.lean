module

public import Marcinkiewicz.SpectralInequality

/-! # Spectral sign of a compact evaluation

On a skew generator tuple the two-sided infinitesimal action is a
commutator. Its trace vanishes on each generator, and on an arbitrary
tensor polynomial the trace scales by the augmentation. The two spectral
inequalities therefore put every eigenvalue of a compact cumulant
evaluation in the closed left half-plane.
-/

public section

namespace Marcinkiewicz

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {V d ι Ω : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

theorem trace_tensorMatrixAction_of_skew (N : V →ₗ[ℝ] Matrix d d ℂ)
    (hN : ∀ v, (N v).conjTranspose = -N v) (A : TensorAlgebra ℝ V) (T : Matrix d d ℂ) :
    (tensorMatrixAction N A T).trace = TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] ℂ) A * T.trace := by
  induction A using TensorAlgebra.induction generalizing T with
  | algebraMap a => simp [Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Complex.real_smul]
  | ι v =>
    simp [tensorMatrixAction, matrixAction_apply, hN, Matrix.trace_mul_comm (N v)]
  | mul A B hA hB => rw [map_mul, Module.End.mul_apply, hA, hB, map_mul, mul_assoc]
  | add A B hA hB => simp [hA, hB, add_mul]

theorem spectralAbscissa_lift_le_zero_of_skew [FiniteDimensional ℝ V] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] Matrix d d ℂ) (hN : ∀ v, (N v).conjTranspose = -N v) :
    sSup (Complex.re '' spectrum ℂ (TensorAlgebra.lift ℝ N A)) ≤ 0 := by
  have ha := scalar_eq_zero_of_expected_exp b A X (hg.mono fun _ h => h.1) he
  have hz : traceDualOne (tensorMatrixAction N A) = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro T
    rw [← trace_eq_traceDualOne_mul, trace_tensorMatrixAction_of_skew N hN, lift_zero_eq_scalar b, ha]
    simp
  have h := (spectral_inequalities b A X hg hi he N).2.1.trans
    (spectral_inequalities b A X hg hi he N).2.2
  rw [hz] at h
  have h0 : sSup (Complex.re '' spectrum ℂ (0 : Matrix d d ℂ)) = 0 := by simp
  linarith

end Marcinkiewicz
