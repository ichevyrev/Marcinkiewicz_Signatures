module

public import Marcinkiewicz.ExponentialWeights
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Evaluation of a tensor exponential

An absolutely summable double series permits summing first over words or
first over powers of the polynomial. These two orders give the word evaluation
of the coefficientwise exponential and the ordinary Banach algebra exponential.
-/

public section

namespace Marcinkiewicz

variable {ι B V : Type*} [NormedRing B]

/-- Joint absolute coefficient majorant over tensor powers and words. -/
theorem summable_weighted_power_coeff (P : MonoidAlgebra ℝ (FreeMonoid ι)) (R : ℝ)
    (hR : 0 ≤ R) :
    Summable (fun p : ℕ × FreeMonoid ι =>
      R ^ p.2.length * |(P ^ p.1).coeff p.2| / p.1.factorial) := by
  classical
  let f (n : ℕ) (w : FreeMonoid ι) := R ^ w.length * |(P ^ n).coeff w| / n.factorial
  have row (n : ℕ) : HasSum (f n) (weightedCoeffNorm R (P ^ n) / n.factorial) := by
    rw [weightedCoeffNorm, Finset.sum_div]
    exact hasSum_sum_of_ne_finset_zero fun w hw => by
      simp only [f, Finsupp.notMem_support_iff.mp hw, abs_zero, mul_zero, zero_div]
  refine (summable_prod_of_nonneg (fun _ => by positivity)).2 ⟨fun n => (row n).summable, ?_⟩
  change Summable (fun n => ∑' w, f n w)
  simp_rw [fun n => (row n).tsum_eq]
  apply Summable.of_nonneg_of_le _ _ (NormedSpace.expSeries_div_hasSum_exp (weightedCoeffNorm R P)).summable
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hR _) (abs_nonneg _))
      (Nat.cast_nonneg _)
  · intro n
    exact div_le_div_of_nonneg_right (weightedCoeffNorm_pow_le R hR P n) (Nat.cast_nonneg _)

/-- Bound the evaluation of a word in terms of a common bound for its letters. -/
theorem norm_word_eval_le (N : ι → B) {R : ℝ} (hR : 0 ≤ R) (hN : ∀ i, ‖N i‖ ≤ R)
    (w : List ι) : ‖(w.map N).prod‖ ≤ R ^ w.length * ‖(1 : B)‖ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul (hN i) ih (norm_nonneg _) hR)

variable [NormedAlgebra ℝ B]

private theorem hasSum_word_eval (P : MonoidAlgebra ℝ (FreeMonoid ι)) (N : ι → B) :
    HasSum (fun w : FreeMonoid ι => P.coeff w • FreeMonoid.lift N w)
      (MonoidAlgebra.lift ℝ B (FreeMonoid ι) (FreeMonoid.lift N) P) := by
  classical
  rw [MonoidAlgebra.lift_apply]
  exact hasSum_sum_of_ne_finset_zero fun w hw => by
    rw [Finsupp.notMem_support_iff.mp hw, zero_smul]

variable [AddCommGroup V] [Module ℝ V]

private theorem word_eval_comp (b : Module.Basis ι ℝ V) (N : V →ₗ[ℝ] B) :
    (MonoidAlgebra.lift ℝ B (FreeMonoid ι) (FreeMonoid.lift fun i => N (b i))).comp
      ((TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid).toAlgHom =
      TensorAlgebra.lift ℝ N := by
  apply TensorAlgebra.hom_ext
  apply b.ext
  intro i
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

variable [CompleteSpace B]

/-- Finite-dimensional real generators may be evaluated in any real Banach algebra.
The word-by-word evaluation of the coefficientwise exponential sums to the
ordinary exponential of the evaluation of the polynomial. -/
theorem hasSum_eval_exp [FiniteDimensional ℝ V] (b : Module.Basis ι ℝ V)
    (A : TensorAlgebra ℝ V) (m : List ι → ℝ)
    (hexp : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial) (m w))
    (N : V →ₗ[ℝ] B) :
    HasSum (fun w : List ι => m w • (w.map (fun i => N (b i))).prod)
      (NormedSpace.exp (TensorAlgebra.lift ℝ N A)) := by
  classical
  let : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let M (i : ι) := N (b i)
  let R : ℝ := ∑ i, ‖M i‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hM (i : ι) : ‖M i‖ ≤ R := Finset.single_le_sum (fun j _ => norm_nonneg (M j)) (Finset.mem_univ i)
  let e := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  let P := e A
  let eval := MonoidAlgebra.lift ℝ B (FreeMonoid ι) (FreeMonoid.lift M)
  let f (p : ℕ × FreeMonoid ι) := ((P ^ p.1).coeff p.2 / p.1.factorial) • FreeMonoid.lift M p.2
  have allterms : Summable f := by
    apply Summable.of_norm_bounded ((summable_weighted_power_coeff P R hR).mul_right ‖(1 : B)‖)
    rintro ⟨n,w⟩
    change ‖((P ^ n).coeff w / n.factorial) • FreeMonoid.lift M w‖ ≤
      R ^ w.length * |(P ^ n).coeff w| / n.factorial * ‖(1 : B)‖
    rw [norm_smul, FreeMonoid.lift_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (n.factorial : ℝ))]
    calc
      _ ≤ (|(P ^ n).coeff w| / n.factorial) * (R ^ w.length * ‖(1 : B)‖) :=
        mul_le_mul_of_nonneg_left (norm_word_eval_le M hR hM w.toList) (by positivity)
      _ = _ := by ring
  have row (n : ℕ) : HasSum (fun w => f (n,w)) ((n.factorial : ℝ)⁻¹ • (eval P) ^ n) := by
    have h := (hasSum_word_eval (P ^ n) M).const_smul ((n.factorial : ℝ)⁻¹)
    simpa [f, eval, div_eq_inv_mul, smul_smul] using h
  have col (w : FreeMonoid ι) : HasSum (fun n => f (n,w)) (m w.toList • FreeMonoid.lift M w) := by
    have h := (hexp w.toList).smul_const (FreeMonoid.lift M w)
    have hcoef (n : ℕ) : (b.tensorAlgebra.repr (A ^ n)) (FreeMonoid.ofList w.toList) =
        (P ^ n).coeff w := by
      change (e (A ^ n)).coeff w = _
      rw [map_pow]
    simpa only [hcoef, f] using h
  have ht := (allterms.hasSum.prod_fiberwise row).unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (eval P))
  have htotal := ((Equiv.prodComm (FreeMonoid ι) ℕ).hasSum_iff.mpr allterms.hasSum).prod_fiberwise col
  rw [ht] at htotal
  have heval : eval P = TensorAlgebra.lift ℝ N A := DFunLike.congr_fun (word_eval_comp b N) A
  rw [heval] at htotal
  simpa only [Function.comp_apply, Function.comp_def, FreeMonoid.toList_ofList, FreeMonoid.lift_ofList, M]
    using FreeMonoid.ofList.hasSum_iff.mpr htotal

end Marcinkiewicz
