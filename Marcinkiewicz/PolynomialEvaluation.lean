module

public import Marcinkiewicz.Nonresonance
public import Marcinkiewicz.Scalar

/-! # Scaling the generators in a tensor evaluation

After scaling a real-linear tuple of complex matrices by the real parameter
r, each matrix entry of a finite tensor polynomial is a polynomial in r.
-/

public section

namespace Marcinkiewicz

open Polynomial

variable {V d ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- Every evaluated tensor polynomial is an entrywise polynomial matrix family
under simultaneous real scaling of the generators. -/
theorem exists_polynomial_matrix_evaluation (N : V →ₗ[ℝ] Matrix d d ℂ)
    (A : TensorAlgebra ℝ V) :
    ∃ P : Matrix d d ℂ[X], ∀ r : ℝ, P.map (evalRingHom (r : ℂ)) =
      TensorAlgebra.lift ℝ (r • N) A := by
  induction A using TensorAlgebra.induction with
  | algebraMap a =>
    refine ⟨(algebraMap ℝ (Matrix d d ℂ) a).map C, fun r => ?_⟩
    rw [AlgHom.commutes]
    ext i j
    exact eval_C
  | ι v =>
    refine ⟨fun i j => X * C (N v i j), fun r => ?_⟩
    ext i j
    change (X * C (N v i j)).eval (r : ℂ) = _
    rw [eval_mul, eval_X, eval_C]
    simp [Complex.real_smul]
  | mul A B hA hB =>
    obtain ⟨P, hP⟩ := hA
    obtain ⟨Q, hQ⟩ := hB
    exact ⟨P * Q, fun r => by rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, hP, hQ, map_mul]⟩
  | add A B hA hB =>
    obtain ⟨P, hP⟩ := hA
    obtain ⟨Q, hQ⟩ := hB
    exact ⟨P + Q, fun r => by rw [← RingHom.mapMatrix_apply, map_add, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, hP, hQ, map_add]⟩

/-- The spectral nonresonance principle applies to scaled evaluations of every
tensor polynomial with vanishing empty-word coefficient. -/
theorem dense_tensor_evaluation_nonresonance (b : Module.Basis ι ℝ V)
    (A : TensorAlgebra ℝ V) (hA : b.tensorAlgebra.repr A 1 = 0)
    (N : V →ₗ[ℝ] Matrix d d ℂ) (S : Set ℂ) (hS : S.Countable) (h0 : 0 ∉ S) :
    Dense {r : ℝ | ∀ δ ∈ S, ∀ z ∈ spectrum ℂ (TensorAlgebra.lift ℝ (r • N) A),
      z + δ ∉ spectrum ℂ (TensorAlgebra.lift ℝ (r • N) A)} := by
  obtain ⟨P, hP⟩ := exists_polynomial_matrix_evaluation N A
  have hz : P.map (evalRingHom 0) = 0 := by
    simpa only [Complex.ofReal_zero, zero_smul, lift_zero_eq_scalar b, hA, map_zero] using hP 0
  simpa only [hP] using dense_spectral_nonresonance P hz S hS h0

end Marcinkiewicz
