module

public import Marcinkiewicz.Levels
public import Marcinkiewicz.ExponentialWeights
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Marcinkiewicz.Summability
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Data.Nat.Choose.Bounds

/-! # Absolute convergence and square integrability of the weighted coefficient series -/

public section

open MeasureTheory
open scoped ENNReal

namespace Marcinkiewicz

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → List ι → ℝ}

theorem levelNorm_nonneg (x : List ι → ℝ) (n : ℕ) : 0 ≤ levelNorm x n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Summability of the weighted homogeneous level norms in L². -/
theorem summable_weighted_level_L2 (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ R : ℝ, 0 < R → Summable (fun n => R^n * levelNorm (fun w => ∫ ω, X ω w ∂μ) n))
    {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ => r^n * Real.sqrt (∫ ω, levelNorm (X ω) n ^ 2 ∂μ)) := by
  let m := fun n => levelNorm (fun w => ∫ ω, X ω w ∂μ) n
  let d : ℝ := Fintype.card ι
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hm n : 0 ≤ m n := levelNorm_nonneg _ _
  have hrad : 0 < r * (2*d+1) := by positivity
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hr.le _) (Real.sqrt_nonneg _))
    (f := fun n : ℕ => (r*(2*d+1))^n * Real.sqrt (m (2*n))) ?_
    (summable_sqrt_even_of_summable_weights hm he hrad)
  intro n
  have hc : ((n+n).choose n : ℝ) ≤ (2 : ℝ)^(n+n) := by
    exact_mod_cast Nat.choose_le_two_pow (n+n) n
  have hb : ∫ ω, levelNorm (X ω) n ^ 2 ∂μ ≤
      ((2*d)^n * Real.sqrt (m (2*n)))^2 := by
    calc
      _ ≤ d^(n+n) * ((n+n).choose n : ℝ) * m (n+n) := integral_sq_levelNorm_le hg h n
      _ ≤ d^(n+n) * (2 : ℝ)^(n+n) * m (n+n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (pow_nonneg hd _)) (hm _)
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (hm _), two_mul n, pow_add, pow_add, mul_pow]
        ring
  have hs : Real.sqrt (∫ ω, levelNorm (X ω) n ^ 2 ∂μ) ≤
      (2*d)^n * Real.sqrt (m (2*n)) := Real.sqrt_le_iff.mpr ⟨by positivity, hb⟩
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  apply hs.trans
  gcongr
  linarith

theorem memLp_levelNorm (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ) (n : ℕ) :
    MemLp (fun ω => levelNorm (X ω) n) 2 μ := by
  apply (memLp_two_iff_integrable_sq _).mpr (integrable_sq_levelNorm hg h n)
  exact (integrable_finsetSum (Finset.univ : Finset (Fin n → ι))
    fun w _ => (h (List.ofFn w)).abs).aestronglyMeasurable

private theorem eLpNorm_two_eq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, f ω ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow, sq_abs, Real.norm_eq_abs, one_div]

/-- At each positive radius, the full weighted absolute coefficient sum converges
almost surely and is a square-integrable random variable. -/
theorem weighted_levelNorm_summable_memLp (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ R : ℝ, 0 < R → Summable (fun n => R^n * levelNorm (fun w => ∫ ω, X ω w ∂μ) n))
    {r : ℝ} (hr : 0 < r) :
    (∀ᵐ ω ∂μ, Summable (fun n : ℕ => r^n * levelNorm (X ω) n)) ∧
    MemLp (fun ω => ∑' n : ℕ, r^n * levelNorm (X ω) n) 2 μ := by
  let f := fun (n : ℕ) ω => r^n * levelNorm (X ω) n
  have hf n : MemLp (f n) 2 μ := (memLp_levelNorm hg h n).const_mul _
  have hn n : eLpNorm (f n) 2 μ =
      ENNReal.ofReal (r^n * Real.sqrt (∫ ω, levelNorm (X ω) n ^ 2 ∂μ)) := by
    change eLpNorm ((r^n) • (fun ω => levelNorm (X ω) n)) 2 μ = _
    rw [eLpNorm_const_smul, eLpNorm_two_eq (memLp_levelNorm hg h n),
      ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    simp [Real.enorm_eq_ofReal_abs, abs_of_pos hr, ENNReal.ofReal_pow hr.le]
  have heLp : ∑' n : ℕ, eLpNorm (f n) 2 μ ≠ ∞ := by
    simp_rw [hn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_weighted_level_L2 hg h he hr)]
    exact ENNReal.ofReal_ne_top
  constructor
  · have hs := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) heLp
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (levelNorm_nonneg _ _), abs_of_pos hr] using hs
  · let F := fun n => (hf n).toLp (f n)
    have hF : ∑' n : ℕ, ‖F n‖ₑ ≠ ∞ := by simpa only [F, Lp.enorm_toLp] using heLp
    have hc : ∀ᵐ ω ∂μ, ∀ n : ℕ, F n ω = f n ω :=
      ae_all_iff.mpr fun n => (hf n).coeFn_toLp
    apply MemLp.ae_eq _ (Lp.memLp (∑' n : ℕ, F n))
    filter_upwards [Lp.coeFn_tsum hF, hc] with ω hw hω
    simpa only [hω] using hw


omit [Fintype ι] in
/-- For an expected tensor exponential the weighted absolute coefficient sum
converges almost surely and belongs to L² at every positive radius. The basis
index is finite because the real vector space is finite-dimensional. -/
theorem weighted_levelNorm_of_expected_exp
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω))
    (h : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) {r : ℝ} (hr : 0 < r) :
    let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
    (∀ᵐ ω ∂μ, Summable (fun n : ℕ => r^n * levelNorm (X ω) n)) ∧
      MemLp (fun ω => ∑' n : ℕ, r^n * levelNorm (X ω) n) 2 μ := by
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let m := fun w => ∫ ω, X ω w ∂μ
  have hm (R : ℝ) (hR : 0 < R) : Summable (fun n => R^n * levelNorm m n) := by
    have hs := summable_weighted_degree_norm (summable_weighted_exp_coeff b A m he R hR.le)
    exact hs.congr (fun n => congrArg (R^n * ·) (levelNorm_eq_tsum m n).symm)
  exact weighted_levelNorm_summable_memLp hg h hm hr

end Marcinkiewicz
