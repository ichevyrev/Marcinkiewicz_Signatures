module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Product measurements for finite tensor cutoffs

Finite positive operator-valued measurements on independent tensor factors allow
scalar estimates on empirical coordinates to imply matrix-order bounds, uniformly
over the state in which a tensor power is measured.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

universe u

/-- Coordinates for a finite tensor power, associated to the left. -/
def Sites (d : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => Sites d n × d

instance sitesFintype (d : Type*) [Fintype d] (n : ℕ) : Fintype (Sites d n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (Sites d n × d))

instance sitesDecidableEq (d : Type*) [DecidableEq d] (n : ℕ) : DecidableEq (Sites d n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Sites d n × d))

variable {d e o : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] [Fintype o]

/-- A positive finite measurement normalized to the identity matrix. -/
structure Measurement (o d : Type*) [Fintype o] [Fintype d] [DecidableEq d] where
  effect : o → Matrix d d ℂ
  nonneg : ∀ a, 0 ≤ effect a
  total : ∑ a, effect a = 1

/-- The measured operator associated to a scalar statistic. -/
noncomputable def Measurement.integrate (E : Measurement o d) (f : o → ℝ) : Matrix d d ℂ :=
  ∑ a, f a • E.effect a

theorem Measurement.integrate_mono (E : Measurement o d) {f g : o → ℝ} (h : ∀ a, f a ≤ g a) :
    E.integrate f ≤ E.integrate g :=
  Finset.sum_le_sum fun a _ => smul_le_smul_of_nonneg_right (h a) (E.nonneg a)

theorem Measurement.integrate_const (E : Measurement o d) (r : ℝ) :
    E.integrate (fun _ => r) = r • 1 := by rw [Measurement.integrate, ← Finset.smul_sum, E.total]

theorem Measurement.integrate_nonneg (E : Measurement o d) {f : o → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ E.integrate f := Finset.sum_nonneg fun a _ => smul_nonneg (h a) (E.nonneg a)

theorem Measurement.integrate_affine (E : Measurement o d) (r t : ℝ) (y : o → ℝ) :
    E.integrate (fun a => r + t * y a) = r • 1 + t • E.integrate y := by
  simp only [Measurement.integrate, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    E.total]

theorem Measurement.integrate_mul (E : Measurement o d) (r : ℝ) (y : o → ℝ) :
    E.integrate (fun a => r * y a) = r • E.integrate y := by
  simp only [Measurement.integrate, mul_smul, Finset.smul_sum]

private theorem exp_linear_bound {t R y : ℝ} (ht : 0 ≤ t) (hR : |y| ≤ R) (hsmall : t*R ≤ 1) :
    Real.exp (t*y) ≤ 1+(t*R)^2+t*y := by
  have hty : |t*y| ≤ t*R := by
    simpa only [abs_mul, abs_of_nonneg ht] using mul_le_mul_of_nonneg_left hR ht
  have hrem := Real.norm_exp_sub_one_sub_id_le (x := t*y)
    (by simpa only [Real.norm_eq_abs] using hty.trans hsmall)
  simp only [Real.norm_eq_abs] at hrem
  have hs := pow_le_pow_left₀ (abs_nonneg (t*y)) hty 2
  linarith [(abs_le.mp hrem).2]

/-- An upper bound for the one-site measured mean gives a quadratic bound for its
matrix-valued Laplace transform. -/
theorem Measurement.integrate_exp_le (E : Measurement o d) (y : o → ℝ) {h t R : ℝ}
    (hmean : E.integrate y ≤ h • 1) (ht : 0 ≤ t) (hR : ∀ a, |y a| ≤ R)
    (hsmall : t*R ≤ 1) :
    E.integrate (fun a => Real.exp (t*y a)) ≤ Real.exp (t*h+(t*R)^2) • 1 := by
  refine (E.integrate_mono (fun a => exp_linear_bound ht (hR a) hsmall)).trans ?_
  rw [E.integrate_affine]
  have hu : t • E.integrate y ≤ t • (h • (1 : Matrix d d ℂ)) :=
    smul_le_smul_of_nonneg_left hmean ht
  have hsum : (1+(t*R)^2) • (1 : Matrix d d ℂ) + t • E.integrate y ≤
      (1+(t*R)^2) • 1 + t • (h • 1) := add_le_add le_rfl hu
  refine hsum.trans ?_
  rw [smul_smul, ← add_smul]
  apply smul_le_smul_of_nonneg_right _ (zero_le_one' (Matrix d d ℂ))
  linarith [Real.add_one_le_exp (t*h+(t*R)^2)]

omit [DecidableEq d] [DecidableEq e] in
private theorem kronecker_le_left {A B : Matrix d d ℂ} {Y : Matrix e e ℂ}
    (h : A ≤ B) (hY : 0 ≤ Y) : A ⊗ₖ Y ≤ B ⊗ₖ Y := by
  apply Matrix.le_iff.mpr
  convert (Matrix.le_iff.mp h).kronecker (Matrix.nonneg_iff_posSemidef.mp hY) using 1
  ext i j
  simp [sub_mul]

omit [DecidableEq d] [DecidableEq e] in
private theorem kronecker_le_right {A B : Matrix d d ℂ} {Y : Matrix e e ℂ}
    (h : A ≤ B) (hY : 0 ≤ Y) : Y ⊗ₖ A ≤ Y ⊗ₖ B := by
  apply Matrix.le_iff.mpr
  convert (Matrix.nonneg_iff_posSemidef.mp hY).kronecker (Matrix.le_iff.mp h) using 1
  ext i j
  simp [mul_sub]

/-- Tensoring two positive matrices multiplies their upper scalar bounds. -/
theorem kronecker_le_scalar {A : Matrix d d ℂ} {B : Matrix e e ℂ} {r s : ℝ}
    (hB : 0 ≤ B) (hr : 0 ≤ r) (ha : A ≤ r • 1) (hb : B ≤ s • 1) :
    A ⊗ₖ B ≤ (r*s) • 1 := by
  have h₁ := kronecker_le_left ha hB
  have h₂ := kronecker_le_right hb (smul_nonneg hr (zero_le_one' (Matrix d d ℂ)))
  simpa only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, mul_comm s r]
    using h₁.trans h₂

/-- Tensor power of one matrix. -/
noncomputable def tensorPower (A : Matrix d d ℂ) : (n : ℕ) → Matrix (Sites d n) (Sites d n) ℂ
  | 0 => 1
  | n+1 => tensorPower A n ⊗ₖ A

theorem tensorPower_le_scalar {A : Matrix d d ℂ} {r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hu : A ≤ r • 1) (n : ℕ) : tensorPower A n ≤ r^n • 1 := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih =>
    rw [tensorPower, pow_succ]
    exact kronecker_le_scalar hA (pow_nonneg hr _) ih hu

/-- Sum of a one-site statistic over an outcome string. -/
def outcomeSum (y : o → ℝ) : (n : ℕ) → Sites o n → ℝ
  | 0, _ => 0
  | n+1, a => outcomeSum y n a.1 + y a.2

omit [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
private theorem sum_kronecker (f : o → Matrix d d ℂ) (B : Matrix e e ℂ) :
    (∑ a, f a) ⊗ₖ B = ∑ a, f a ⊗ₖ B := by
  ext i j
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
private theorem kronecker_sum (A : Matrix d d ℂ) {p : Type*} [Fintype p] (f : p → Matrix e e ℂ) :
    A ⊗ₖ (∑ a, f a) = ∑ a, A ⊗ₖ f a := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Product measurement on the full tensor power. -/
noncomputable def Measurement.product (E : Measurement o d) : (n : ℕ) → Measurement (Sites o n) (Sites d n)
  | 0 => { effect := fun _ => 1, nonneg := fun _ => zero_le_one, total := by
              change (∑ _ : PUnit, (1 : Matrix PUnit PUnit ℂ)) = 1
              simp }
  | n+1 => {
      effect := fun a => (E.product n).effect a.1 ⊗ₖ E.effect a.2
      nonneg := fun a => Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp ((E.product n).nonneg a.1)).kronecker
          (Matrix.nonneg_iff_posSemidef.mp (E.nonneg a.2)))
      total := by
        change (∑ a : Sites o n × o, (E.product n).effect a.1 ⊗ₖ E.effect a.2) = 1
        rw [Fintype.sum_prod_type]
        simp only [← kronecker_sum, E.total, ← sum_kronecker, (E.product n).total,
          Matrix.one_kronecker_one] }

/-- Matrix-valued Laplace transform of an empirical sum, exactly factorized before
choosing any (possibly entangled) state on the tensor product. -/
theorem Measurement.product_exp (E : Measurement o d) (y : o → ℝ) (t : ℝ) (n : ℕ) :
    (E.product n).integrate (fun a => Real.exp (t * outcomeSum y n a)) =
      tensorPower (E.integrate (fun a => Real.exp (t * y a))) n := by
  induction n with
  | zero =>
    change (∑ _ : PUnit, Real.exp (t*0) • (1 : Matrix PUnit PUnit ℂ)) = 1
    simp
  | succ n ih =>
    change (∑ a : Sites o n × o, Real.exp (t * (outcomeSum y n a.1 + y a.2)) •
      ((E.product n).effect a.1 ⊗ₖ E.effect a.2)) = _
    rw [tensorPower, ← ih, Measurement.integrate, Measurement.integrate, sum_kronecker,
      Fintype.sum_prod_type]
    simp only [kronecker_sum, Matrix.smul_kronecker, Matrix.kronecker_smul, Finset.smul_sum, smul_smul,
      mul_add, Real.exp_add]

/-- A dimension-independent Chernoff bound in matrix order for the empirical outcome
mean. In particular it holds in every state on the tensor power. -/
theorem Measurement.product_halfspace_le (E : Measurement o d) (y : o → ℝ) {h c t R : ℝ}
    (hmean : E.integrate y ≤ h • 1) (ht : 0 ≤ t) (hR : ∀ a, |y a| ≤ R)
    (hsmall : t*R ≤ 1) (n : ℕ) :
    (E.product n).integrate (fun a => if (n : ℝ)*c ≤ outcomeSum y n a then 1 else 0) ≤
      Real.exp (n*(t*(h-c)+(t*R)^2)) • 1 := by
  let k := Real.exp (-(t*(n*c)))
  have hmark (a : Sites o n) : (if (n : ℝ)*c ≤ outcomeSum y n a then 1 else 0) ≤
      k * Real.exp (t* outcomeSum y n a) := by
    split_ifs with ha
    · rw [show k = _ from rfl, ← Real.exp_add]
      apply Real.one_le_exp
      linarith [mul_le_mul_of_nonneg_left ha ht]
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpow := tensorPower_le_scalar
    (E.integrate_nonneg (fun a => (Real.exp_pos (t*y a)).le))
    (Real.exp_pos _).le (E.integrate_exp_le y hmean ht hR hsmall) n
  calc
    _ ≤ _ := (E.product n).integrate_mono hmark
    _ = k • tensorPower (E.integrate (fun a => Real.exp (t*y a))) n := by
      rw [Measurement.integrate_mul, Measurement.product_exp]
    _ ≤ k • (Real.exp (t*h+(t*R)^2)^n • 1) := smul_le_smul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = _ := by
      dsimp only [k]
      rw [smul_smul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      ring

/-- Every fixed positive gap beyond the one-site support has exponentially small
matrix mass, measured in the ordinary operator norm. -/
theorem Measurement.exists_halfspace_norm_bound (E : Measurement o d) (y : o → ℝ)
    {h c : ℝ} (hmean : E.integrate y ≤ h • 1) (hgap : h < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ,
      ‖(E.product n).integrate (fun a => if (n : ℝ)*c ≤ outcomeSum y n a then 1 else 0)‖ ≤
        Real.exp (-(n*γ)) := by
  let R := ∑ a, |y a|
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hyr (a : o) : |y a| ≤ R := Finset.single_le_sum (fun a _ => abs_nonneg (y a)) (Finset.mem_univ a)
  let M := 1 + R + R^2
  have hm : 0 < M := by dsimp [M]; positivity
  let t := min 1 (c-h) / (2*M)
  have ht : 0 < t := div_pos (lt_min zero_lt_one (sub_pos.mpr hgap)) (by positivity)
  have htM : t * (2*M) = min 1 (c-h) := div_mul_cancel₀ _ (by positivity)
  have hsmall : t*R ≤ 1 := by
    have h₁ := min_le_left (1 : ℝ) (c-h)
    have h₂ : R ≤ 2*M := by dsimp [M]; nlinarith [sq_nonneg R]
    exact (mul_le_mul_of_nonneg_left h₂ ht.le).trans (htM.le.trans h₁)
  have hneg : t*(h-c)+(t*R)^2 < 0 := by
    have h₁ := min_le_right (1 : ℝ) (c-h)
    have h₂ : R^2 < 2*M := by dsimp [M]; nlinarith [sq_nonneg R]
    have h₃ : t*R^2 < c-h := (mul_lt_mul_of_pos_left h₂ ht).trans_le (htM.le.trans h₁)
    nlinarith [mul_lt_mul_of_pos_left h₃ ht]
  refine ⟨-(t*(h-c)+(t*R)^2), neg_pos.mpr hneg, fun n => ?_⟩
  have hnon := (E.product n).integrate_nonneg
    (f := fun a => if (n : ℝ)*c ≤ outcomeSum y n a then 1 else 0) (fun _ => by split_ifs <;> norm_num)
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos _).le hnon).mpr
  rw [Algebra.algebraMap_eq_smul_one]
  simpa only [mul_neg, neg_neg] using E.product_halfspace_le y hmean ht.le hyr hsmall n

end Marcinkiewicz.FiniteCutoff
