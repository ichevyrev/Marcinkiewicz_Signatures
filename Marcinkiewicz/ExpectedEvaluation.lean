module

public import Marcinkiewicz.EvaluateExponential
public import Marcinkiewicz.RandomEvaluation

/-! # The expected value of a full tensor evaluation

This is the first expectation identity in Lemma 2 of the manuscript.
The target can be any real Banach algebra.
-/

public section

open MeasureTheory

namespace Marcinkiewicz

theorem integral_word_evaluation_eq_exp
    {V ι Ω B : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] B) :
    (∫ ω, ∑' w : List ι, X ω w • (w.map (fun i => N (b i))).prod ∂μ) =
      NormedSpace.exp (TensorAlgebra.lift ℝ N A) :=
  (random_word_evaluation b A X hg hi he (fun i => N (b i))).2.2.unique
    (hasSum_eval_exp b A _ he N)

end Marcinkiewicz
