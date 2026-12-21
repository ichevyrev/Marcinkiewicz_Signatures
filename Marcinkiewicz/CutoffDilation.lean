module

public import Marcinkiewicz.CutoffUpper
public import Marcinkiewicz.CollectiveCutoff
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite dilations of product measurements

Stacking positive square roots of the effects realizes a finite measurement as
a compression of diagonal observables. Tensor powers realize product measurements
on exactly the Hilbert spaces of the collective Lie representation.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder
open Filter

variable {d e o : Type*} [Fintype d] [DecidableEq d] [Fintype o] [DecidableEq o]

/-- Pull a one-site readout map through a string of outcomes. -/
def siteMap (f : e → o) : (n : ℕ) → Sites e n → Sites o n
  | 0, _ => PUnit.unit
  | n+1, a => (siteMap f n a.1, f a.2)

/-- The rectangular isometry of a finite positive measurement. -/
noncomputable def Measurement.dilation (E : Measurement o d) : Matrix (o × d) d ℂ :=
  fun p j => CFC.sqrt (E.effect p.1) p.2 j

omit [DecidableEq o] in
private theorem sqrt_effect_square (E : Measurement o d) (a : o) :
    (CFC.sqrt (E.effect a)).conjTranspose * CFC.sqrt (E.effect a) = E.effect a := by
  change star (CFC.sqrt (E.effect a)) * CFC.sqrt (E.effect a) = _
  rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq, CFC.sqrt_mul_sqrt_self _ (E.nonneg a)]

/-- Diagonal readouts compress to exactly their measured operator. -/
theorem Measurement.compress_diagonal (E : Measurement o d) (f : o → ℝ) :
    E.dilation.conjTranspose * Matrix.diagonal (fun p : o × d => (f p.1 : ℂ)) * E.dilation =
      E.integrate f := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Measurement.dilation,
    Fintype.sum_prod_type, Measurement.integrate, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro a _
  have he := congrFun (congrFun (sqrt_effect_square E a) i) j
  rw [Matrix.mul_apply] at he
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_apply]
  ring

theorem Measurement.dilation_isometry (E : Measurement o d) :
    E.dilation.conjTranspose * E.dilation = 1 := by
  simpa only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, E.integrate_const, one_smul]
    using E.compress_diagonal (fun _ => 1)

/-- The diagonal selector of a single classical readout. -/
noncomputable def readoutProjection [DecidableEq e] (r : e → o) (a : o) : Matrix e e ℂ :=
  Matrix.diagonal fun p => if r p = a then 1 else 0

private theorem readoutProjection_prod {i j k l : Type*} [DecidableEq i] [DecidableEq j]
    [DecidableEq k] [DecidableEq l] (r : i → k) (s : j → l) (a : k) (b : l) :
    readoutProjection (fun p : i × j => (r p.1, s p.2)) (a,b) =
      readoutProjection r a ⊗ₖ readoutProjection s b := by
  rw [readoutProjection, readoutProjection, readoutProjection, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem Measurement.compress_projection (E : Measurement o d) (a : o) :
    E.dilation.conjTranspose * readoutProjection Prod.fst a * E.dilation = E.effect a := by
  simpa only [Measurement.integrate, readoutProjection, apply_ite (fun x : ℝ => (x : ℂ)),
    Complex.ofReal_one, Complex.ofReal_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using E.compress_diagonal (fun u => if u = a then 1 else 0)

theorem compress_kronecker {a b c d : Type*} [Fintype a] [Fintype b]
    (v : Matrix a c ℂ) (w : Matrix b d ℂ) (P : Matrix a a ℂ) (Q : Matrix b b ℂ) :
    (v ⊗ₖ w).conjTranspose * (P ⊗ₖ Q) * (v ⊗ₖ w) =
      (v.conjTranspose * P * v) ⊗ₖ (w.conjTranspose * Q * w) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Tensor products of the dilation compress classical cylinder projections to the
corresponding positive effects of the product measurement. -/
theorem Measurement.product_compress_projection (E : Measurement o d) (n : ℕ) (a : Sites o n) :
    let V := tensorEmbedding E.dilation n
    V.conjTranspose * readoutProjection (siteMap Prod.fst n) a * V = (E.product n).effect a := by
  induction n with
  | zero =>
    let : Unique (Sites o 0) := inferInstanceAs (Unique PUnit)
    have hp : readoutProjection (siteMap (Prod.fst : o × d → o) 0) a = 1 := by
      have ha (p : Sites (o × d) 0) : siteMap Prod.fst 0 p = a := Subsingleton.elim _ _
      simp [readoutProjection, ha, Matrix.diagonal_one]
    dsimp only
    rw [hp, Matrix.mul_one, tensorEmbedding_isometry _ E.dilation_isometry]
    rfl
  | succ n ih =>
    have he := compress_kronecker (tensorEmbedding E.dilation n) E.dilation
      (readoutProjection (siteMap Prod.fst n) a.1) (readoutProjection Prod.fst a.2)
    rw [← readoutProjection_prod, ih a.1, E.compress_projection] at he
    exact he

/-- Compressing an arbitrary diagonal statistic gives its product-measurement integral. -/
theorem Measurement.product_compress_diagonal (E : Measurement o d) (n : ℕ) (f : Sites o n → ℝ) :
    let V := tensorEmbedding E.dilation n
    V.conjTranspose * Matrix.diagonal (fun p => (f (siteMap Prod.fst n p) : ℂ)) * V =
      (E.product n).integrate f := by
  let V := tensorEmbedding E.dilation n
  have he : Matrix.diagonal (fun p => (f (siteMap (Prod.fst : o × d → o) n p) : ℂ)) =
      ∑ a, f a • readoutProjection (siteMap Prod.fst n) a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [readoutProjection, Matrix.sum_apply, Matrix.smul_apply, smul_ite, eq_comm]
    · simp [readoutProjection, Matrix.sum_apply, Matrix.smul_apply, hij]
  change V.conjTranspose * _ * V = _
  rw [he, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, V, E.product_compress_projection, Measurement.integrate]

end Marcinkiewicz.FiniteCutoff
