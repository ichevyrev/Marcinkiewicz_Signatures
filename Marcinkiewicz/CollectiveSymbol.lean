module

public import Marcinkiewicz.CollectiveRemainder
public import Marcinkiewicz.CollectiveComparison
public import Marcinkiewicz.MatrixPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Leading words in the collective representation

A homogeneous Lie factor on the one-site space becomes one collective
generator. Its tensor degree contributes only to the scalar dilation and phase.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] LieRing.ofAssociativeRing

variable {ι V d : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- On a skew-Hermitian one-site matrix this is its Hermitian observable. -/
noncomputable def observable (X : Matrix d d ℂ) : Matrix d d ℂ := (-Complex.I) • X

theorem observable_isHermitian {X : Matrix d d ℂ} (h : star X = -X) :
    (observable X).IsHermitian := by
  change star ((-Complex.I) • X) = _
  rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, h, smul_neg, observable, neg_smul]

private theorem matrixProduct_smul (S : ι → Matrix d d ℂ) (c : ι → ℂ) (w : List ι) :
    (w.map (fun i => c i • S i)).prod = (w.map c).prod • (w.map S).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]

theorem symmetrisedMatrixProduct_smul (S : ι → Matrix d d ℂ) (c : ι → ℂ) (w : List ι) :
    symmetrisedMatrixProduct (fun i => c i • S i) w = (w.map c).prod • symmetrisedMatrixProduct S w := by
  have he : w.permutations.map (fun v => (v.map (fun i => c i • S i)).prod) =
      w.permutations.map (fun v => (w.map c).prod • (v.map S).prod) := by
    apply List.map_congr_left
    intro v hv
    rw [matrixProduct_smul, ((List.perm_of_mem_permutations hv).map c).prod_eq]
  rw [symmetrisedMatrixProduct, symmetrisedMatrixProduct, he, smul_comm]
  congr 1
  simp only [List.smul_sum, List.map_map, Function.comp_def]

theorem symmetrisedMatrixProduct_smul_real (S : ι → Matrix d d ℂ) (c : ι → ℝ) (w : List ι) :
    symmetrisedMatrixProduct (fun i => c i • S i) w = (w.map c).prod • symmetrisedMatrixProduct S w := by
  have hh := symmetrisedMatrixProduct_smul S (fun i => (c i : ℂ)) w
  simp only [Complex.coe_smul] at hh
  rw [← Complex.coe_smul (w.map c).prod]
  convert hh using 2
  exact (Complex.ofRealHom.map_list_prod (w.map c)).trans (by rw [List.map_map]; rfl)

private theorem list_prod_pow_weight {R : Type*} [CommMonoid R] (a b : R) (h : ι → ℕ)
    (w : List ι) : (w.map (fun i => a * b ^ h i)).prod = a^w.length * b^(w.map h).sum := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, ih, pow_succ, pow_add]; ac_rfl

theorem collectiveLie_eq_smul_observable (X : Matrix d d ℂ) {n : ℕ} (hn : 0 < n) :
    collectiveLie d n X = ((n : ℂ) * Complex.I) • collectiveMean (observable X) n := by
  rw [collectiveMean, ← Complex.coe_smul, observable, map_smul, smul_smul, smul_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  rw [show (n : ℂ) * Complex.I * (n : ℂ)⁻¹ * -Complex.I = 1 by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn']; simp, one_smul]

variable (N : V →ₗ[ℝ] Matrix d d ℂ)
  (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
  (deg : ι → ℕ) (hdeg : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ deg i)

include hdeg in
theorem lift_collective_symmetrised_word (w : List ι) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    let M := fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n
    TensorAlgebra.lift ℝ (collectiveTuple N n s) (symmetrisedProduct (w.map H)) =
      (((n : ℂ) * Complex.I)^w.length * s^(w.map deg).sum) • symmetrisedMatrixProduct M w := by
  let M := fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n
  have he : (fun i => TensorAlgebra.lift ℝ (collectiveTuple N n s) (H i)) =
      fun i => (((n : ℂ) * Complex.I) * s ^ deg i) • M i := by
    funext i
    rw [lift_collectiveTuple_homogeneous N n s (H i).property (hdeg i),
      collectiveLie_eq_smul_observable _ hn, smul_smul, mul_comm]
  rw [lift_symmetrisedProduct, he, symmetrisedMatrixProduct_smul, list_prod_pow_weight]

end Marcinkiewicz.FiniteCutoff
