module

public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The scalar part of a polynomial signature cumulant

Taking the empty-word coefficient in the expectation identity gives
`Real.exp (A₀) = 1` and hence `A₀ = 0` (Section 1, after Theorem 1).
-/

public section

open MeasureTheory

namespace Marcinkiewicz

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem coeff_empty_mul
    (x y : MonoidAlgebra ℝ (FreeMonoid ι)) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 1 := by
  have h : UniqueMul x.coeff.support y.coeff.support 1 1 := by
    intro a b _ _ hab
    obtain ⟨ha, hb⟩ : a.toList = [] ∧ b.toList = [] := by
      simpa using congrArg FreeMonoid.toList hab
    exact ⟨FreeMonoid.toList.injective ha, FreeMonoid.toList.injective hb⟩
  simpa using MonoidAlgebra.coeff_mul_mul_of_uniqueMul h

private theorem coeff_empty_pow (x : MonoidAlgebra ℝ (FreeMonoid ι)) (n : ℕ) :
    (x ^ n).coeff 1 = x.coeff 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, coeff_empty_mul, ih]

/-- Taking the scalar coordinate of a tensor power commutes with the power. -/
theorem tensorAlgebra_repr_one_pow (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V)
    (n : ℕ) : b.tensorAlgebra.repr (A ^ n) 1 = (b.tensorAlgebra.repr A 1) ^ n := by
  let e := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have coord (P : TensorAlgebra ℝ V) :
      b.tensorAlgebra.repr P 1 = (e P).coeff 1 := by rfl
  rw [coord, coord, map_pow, coeff_empty_pow]

/-- Evaluation at the zero tuple retains exactly the empty-word coefficient. -/
theorem lift_zero_eq_scalar {B : Type*} [Ring B] [Algebra ℝ B]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) :
    TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] B) A = algebraMap ℝ B (b.tensorAlgebra.repr A 1) := by
  classical
  let e := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  change TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] B) A = algebraMap ℝ B ((e A).coeff 1)
  induction A using TensorAlgebra.induction with
  | algebraMap a =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    have hv (i : ι) : (e (TensorAlgebra.ι ℝ (b i))).coeff 1 = 0 := by
      have hgen : e (TensorAlgebra.ι ℝ (b i)) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
        simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [hgen, MonoidAlgebra.coeff_single]
      apply Finsupp.single_eq_of_ne
      intro heq
      have hh := congrArg FreeMonoid.toList heq
      simp at hh
    rw [← b.linearCombination_repr v]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, hv]
  | mul A B hA hB => simp [map_mul, coeff_empty_mul, hA, hB]
  | add A B hA hB => simp [hA, hB]

/-- The expected-exponential identity forces a real cumulant to have scalar part zero
when the random series has unit empty-word coefficient almost surely. -/
theorem scalar_eq_zero_of_expected_exp (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → List ι → ℝ) (hunit : ∀ᵐ ω ∂μ, X ω [] = 1)
    (hexp : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) : b.tensorAlgebra.repr A 1 = 0 := by
  have h : HasSum (fun n : ℕ => (b.tensorAlgebra.repr A 1) ^ n / n.factorial)
      (∫ ω, X ω [] ∂μ) := by
    simpa only [FreeMonoid.ofList_nil, tensorAlgebra_repr_one_pow] using hexp []
  have hscalar := h.unique (NormedSpace.expSeries_div_hasSum_exp (b.tensorAlgebra.repr A 1))
  rw [integral_congr_ae hunit, integral_const, probReal_univ, one_smul,
    ← Real.exp_eq_exp_ℝ] at hscalar
  exact (Real.exp_eq_one_iff _).mp hscalar.symm

end Marcinkiewicz
