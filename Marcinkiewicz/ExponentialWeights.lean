module

public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-! # Weighted absolute summability of the tensor exponential

The coefficient norm on word polynomials with weight `R ^ w.length` is
submultiplicative. The exponential series therefore has summable weighted
absolute coefficients at every nonnegative radius (Lemma 2, estimate `eq:majorant`).
-/

public section

open Filter

namespace Marcinkiewicz

variable {ι : Type*}

/-- Sum of the weighted absolute coefficients of a word polynomial. -/
@[expose] noncomputable def weightedCoeffNorm (R : ℝ) (P : MonoidAlgebra ℝ (FreeMonoid ι)) : ℝ :=
  ∑ w ∈ P.coeff.support, R ^ w.length * |P.coeff w|

private theorem sum_weighted_coeff_mul_le (R : ℝ) (hR : 0 ≤ R)
    (P Q : MonoidAlgebra ℝ (FreeMonoid ι)) (s : Finset (FreeMonoid ι)) :
    ∑ w ∈ s, R ^ w.length * |(P * Q).coeff w| ≤
      weightedCoeffNorm R P * weightedCoeffNorm R Q := by
  classical
  let term (u v w : FreeMonoid ι) :=
    if u * v = w then (R ^ u.length * |P.coeff u|) * (R ^ v.length * |Q.coeff v|) else 0
  have bound (w : FreeMonoid ι) :
      R ^ w.length * |(P * Q).coeff w| ≤
        ∑ u ∈ P.coeff.support, ∑ v ∈ Q.coeff.support, term u v w := by
    rw [MonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    calc
      _ ≤ R ^ w.length * ∑ u ∈ P.coeff.support, ∑ v ∈ Q.coeff.support,
          |if u * v = w then P.coeff u * Q.coeff v else 0| := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR _)
        exact (Finset.abs_sum_le_sum_abs ..).trans
          (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs ..)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : u * v = w
        · subst w
          simp [term, FreeMonoid.length_mul, pow_add, abs_mul]
          ring
        · simp [term, h]
  calc
    _ ≤ ∑ w ∈ s, ∑ u ∈ P.coeff.support, ∑ v ∈ Q.coeff.support, term u v w :=
      Finset.sum_le_sum fun w _ => bound w
    _ = ∑ u ∈ P.coeff.support, ∑ v ∈ Q.coeff.support, ∑ w ∈ s, term u v w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ ≤ ∑ u ∈ P.coeff.support, ∑ v ∈ Q.coeff.support,
        (R ^ u.length * |P.coeff u|) * (R ^ v.length * |Q.coeff v|) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      simp only [term, Finset.sum_ite_eq]
      split
      · exact le_rfl
      · positivity
    _ = _ := by
      rw [weightedCoeffNorm, weightedCoeffNorm, Finset.sum_mul]
      simp_rw [Finset.mul_sum]

theorem weightedCoeffNorm_mul_le (R : ℝ) (hR : 0 ≤ R)
    (P Q : MonoidAlgebra ℝ (FreeMonoid ι)) :
    weightedCoeffNorm R (P * Q) ≤ weightedCoeffNorm R P * weightedCoeffNorm R Q :=
  sum_weighted_coeff_mul_le R hR P Q _

private theorem weightedCoeffNorm_one (R : ℝ) :
    weightedCoeffNorm R (1 : MonoidAlgebra ℝ (FreeMonoid ι)) = 1 := by
  classical
  rw [weightedCoeffNorm, MonoidAlgebra.support_coeff_one]
  change (∑ w ∈ ({1} : Finset (FreeMonoid ι)), _) = _
  simp

/-- Submultiplicativity bounds the weighted norm of every tensor power. -/
theorem weightedCoeffNorm_pow_le (R : ℝ) (hR : 0 ≤ R)
    (P : MonoidAlgebra ℝ (FreeMonoid ι)) (n : ℕ) :
    weightedCoeffNorm R (P ^ n) ≤ weightedCoeffNorm R P ^ n := by
  induction n with
  | zero => simp [weightedCoeffNorm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weightedCoeffNorm_mul_le R hR _ _).trans <|
      mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (pow_nonneg hR _) (abs_nonneg _))

/-- The exponential of a tensor polynomial has absolutely summable coefficients
after scaling the letters by any nonnegative real `R`. -/
theorem summable_weighted_exp_coeff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (m : List ι → ℝ)
    (hexp : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial) (m w))
    (R : ℝ) (hR : 0 ≤ R) : Summable (fun w : List ι => R ^ w.length * |m w|) := by
  classical
  let e := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  let P := e A
  let C := weightedCoeffNorm R P
  have coeff_pow (n : ℕ) (w : List ι) :
      b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) =
        (P ^ n).coeff (FreeMonoid.ofList w) := by
    change (e (A ^ n)).coeff _ = _
    rw [map_pow]
  let a (n : ℕ) (w : List ι) := (P ^ n).coeff (FreeMonoid.ofList w) / n.factorial
  have hsum (w : List ι) : HasSum (fun n => a n w) (m w) := by
    simpa only [a, coeff_pow] using hexp w
  have row_bound (s : Finset (List ι)) (n : ℕ) :
      ∑ w ∈ s, R ^ w.length * |a n w| ≤ C ^ n / n.factorial := by
    have h := sum_weighted_coeff_mul_le R hR (P ^ n) 1 (s.map FreeMonoid.ofList.toEmbedding)
    simp only [mul_one, weightedCoeffNorm_one, Finset.sum_map, Equiv.toEmbedding_apply] at h
    calc
      _ = (∑ w ∈ s, R ^ w.length * |(P ^ n).coeff (FreeMonoid.ofList w)|) / n.factorial := by
        simp [a, abs_div, Finset.sum_div, mul_div_assoc]
      _ ≤ C ^ n / n.factorial :=
        div_le_div_of_nonneg_right (h.trans (weightedCoeffNorm_pow_le R hR P n))
          (Nat.cast_nonneg _)
  apply summable_of_sum_le (c := NormedSpace.exp C) (fun w => mul_nonneg (pow_nonneg hR _) (abs_nonneg _))
  intro s
  apply le_of_tendsto_of_tendsto' (b := (atTop : Filter (Finset ℕ)))
    (f := fun t => ∑ w ∈ s, R ^ w.length * |∑ n ∈ t, a n w|)
    (g := fun t => ∑ n ∈ t, C ^ n / n.factorial)
  · exact tendsto_finsetSum _ (fun w _ => tendsto_const_nhds.mul (hsum w).abs)
  · exact NormedSpace.expSeries_div_hasSum_exp C
  · intro t
    calc
      _ ≤ ∑ w ∈ s, ∑ n ∈ t, R ^ w.length * |a n w| := by
        apply Finset.sum_le_sum
        intro w _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (pow_nonneg hR _)
      _ = _ := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun n _ => row_bound s n

/-- Regroup a weighted absolute coefficient estimate by tensor degree. -/
theorem summable_weighted_degree_norm {m : List ι → ℝ} {R : ℝ}
    (h : Summable (fun w : List ι => R ^ w.length * |m w|)) :
    Summable (fun n : ℕ => R ^ n * ∑' w : {w : List ι // w.length = n}, |m w|) := by
  have h' := (h.hasSum.tsum_fiberwise List.length).summable
  refine h'.congr (fun n => ?_)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  rw [show w.val.length = n from w.property]

end Marcinkiewicz
