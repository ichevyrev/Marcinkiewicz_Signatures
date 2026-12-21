module

public import Marcinkiewicz.CollectiveSymbol
public import Marcinkiewicz.CutoffPolynomial

/-! # The trace-dual leading symbol of a collective word -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {ι V d : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- The real coefficient of the Hermitian part of a scaled skew generator. -/
noncomputable def phaseCoefficient (u : ℂ) (h : ℕ) : ℝ := 2 * (Complex.I * u^h).re

theorem phaseCoefficient_exp (θ : ℝ) (h : ℕ) :
    phaseCoefficient (Complex.exp (θ * Complex.I)) h = -2 * Real.sin (h * θ) := by
  rw [phaseCoefficient, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]
  ring

private theorem hermitianPart_smul (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (z : ℂ) :
    z • Y + star (z • Y) = (2 * z.re : ℝ) • Y := by
  rw [star_smul, show star Y = Y from hY, ← add_smul]
  change (z + (starRingEnd ℂ) z) • Y = _
  rw [Complex.add_conj, Complex.coe_smul]

private theorem matrix_commutator_bound (X Y : Matrix d d ℂ) :
    ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq ?_)
  ring

private theorem product_weight {α : Type*} [CommMonoid α] (c b : α) (h : ι → ℕ) (w : List ι) :
    (w.map (fun i => c * b ^ h i)).prod = c ^ w.length * b ^ (w.map h).sum := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, ih,
      pow_succ, pow_add]; ac_rfl

/-- A skew-Hermitian generator map takes every Lie polynomial to a
skew-Hermitian matrix. -/
theorem star_lift_lie_of_skew (N : V →ₗ[ℝ] Matrix d d ℂ) (hN : ∀ v, star (N v) = -N v)
    {a : TensorAlgebra ℝ V}
    (ha : a ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))) :
    star (TensorAlgebra.lift ℝ N a) = -TensorAlgebra.lift ℝ N a := by
  let F := TensorAlgebra.lift ℝ N
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem _ hv => obtain ⟨v, rfl⟩ := hv; simpa using hN v
  | zero => simp
  | add a c _ _ ha hc => simp [ha, hc, add_comm]
  | smul a c _ hc => simp [star_smul, hc]
  | lie a c _ _ ha hc =>
    change star (F (a*c-c*a)) = -F (a*c-c*a)
    simp [F, star_mul, ha, hc]

private theorem norm_collective_substitution_le [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (deg : ι → ℕ) (hdeg : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ deg i)
    (hs : ∀ i, star (TensorAlgebra.lift ℝ N (H i)) = -TensorAlgebra.lift ℝ N (H i))
    (w : List ι) {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) {u : ℂ} (hu : ‖u‖ = 1) :
    let X := fun i => TensorAlgebra.lift ℝ N (H i)
    let g := collectiveTuple N n ((R : ℂ) * u)
    let Z := fun i => TensorAlgebra.lift ℝ g (H i)
    ‖traceDualOne (tensorMatrixAction g (symmetrisedProduct (w.map H))) -
      symmetrisedMatrixProduct (fun i => Z i + star (Z i)) w‖ ≤
      ((w.length.choose 2 : ℝ) * (w.map (fun i => 2 * ‖X i‖)).prod) *
        (n : ℝ)^(w.length - 1) * R^(w.map deg).sum := by
  let X := fun i => TensorAlgebra.lift ℝ N (H i)
  let W := fun i => collectiveLie d n (X i)
  let g := collectiveTuple N n ((R : ℂ)*u)
  let c := fun i => ((R : ℂ)*u)^deg i
  have hz i : TensorAlgebra.lift ℝ g (H i) = c i • W i :=
    lift_collectiveTuple_homogeneous N n _ (H i).property (hdeg i)
  have hW i : star (W i) = -W i := by
    change star (collectiveLie d n (X i)) = _
    rw [← collectiveLie_star, show star (X i) = -X i from hs i, map_neg]
  have hphase i : ‖c i‖ = R^deg i := by simp [c, norm_pow, hu, abs_of_nonneg hR]
  have hw i : 2 * ‖W i‖ ≤ n * (2 * ‖X i‖) := by
    exact (mul_le_mul_of_nonneg_left (norm_collectiveLie_le (X i) n) (by positivity)).trans_eq (by ring)
  have hb i j : 2 * ‖W i * W j - W j * W i‖ ≤ (1 : ℝ) * n * (2 * ‖X i‖) * (2 * ‖X j‖) := by
    have hlie := (collectiveLie d n).map_lie (X i) (X j)
    change collectiveLie d n (X i * X j - X j * X i) = W i * W j - W j * W i at hlie
    rw [← hlie]
    refine (mul_le_mul_of_nonneg_left ((norm_collectiveLie_le _ n).trans
      (mul_le_mul_of_nonneg_left (matrix_commutator_bound _ _) (by positivity))) (by positivity)).trans_eq ?_
    ring
  have htotal := norm_traceDualOne_symmetrisedProduct_sub_le_of_skew g H deg W c
    (fun i => 2 * ‖X i‖) zero_le_one (Nat.cast_pos.mpr hn) hz hW hphase hw hb w
  simpa only [mul_one] using htotal

/-- Lemma 11. The error in substituting the Hermitian parts Z + Z* is
bounded uniformly in the angle with the stated binomial constant. -/
theorem norm_symmetric_substitution_error_le [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ) (hN : ∀ v, star (N v) = -N v)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (deg : ι → ℕ) (hdeg : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ deg i)
    (w : List ι) {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    let g := collectiveTuple N n ((R : ℂ) * Complex.exp (θ * Complex.I))
    let Z := fun i => TensorAlgebra.lift ℝ g (H i)
    let S := fun i => Z i + star (Z i)
    ‖traceDualOne (tensorMatrixAction g (symmetrisedProduct (w.map H))) -
      symmetrisedMatrixProduct S w‖ ≤
      ((w.length.choose 2 : ℝ) * (w.map (fun i => 2 * ‖TensorAlgebra.lift ℝ N (H i)‖)).prod) *
        (n : ℝ)^(w.length - 1) * R^(w.map deg).sum :=
  norm_collective_substitution_le N H deg hdeg (fun i => star_lift_lie_of_skew N hN (H i).property)
    w hn hR (Complex.norm_exp_ofReal_mul_I θ)

/-- At fixed one-site tuple and arbitrary phase, a symmetrised word in k primitive
factors has error O(n^(k-1) R^h). The bound is uniform in the phase and the
dimension of the collective representation. -/
theorem norm_traceDualOne_collective_word_sub_symbol_le [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (deg : ι → ℕ) (hdeg : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ deg i)
    (hs : ∀ i, star (TensorAlgebra.lift ℝ N (H i)) = -TensorAlgebra.lift ℝ N (H i))
    (w : List ι) {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) {u : ℂ} (hu : ‖u‖ = 1) :
    let X := fun i => TensorAlgebra.lift ℝ N (H i)
    let g := collectiveTuple N n ((R : ℂ) * u)
    let M := fun i => phaseCoefficient u (deg i) • collectiveMean (observable (X i)) n
    ‖traceDualOne (tensorMatrixAction g (symmetrisedProduct (w.map H))) -
      ((n : ℝ)^w.length * R^(w.map deg).sum) • symmetrisedMatrixProduct M w‖ ≤
      ((w.length.choose 2 : ℝ) * (w.map (fun i => 2 * ‖X i‖)).prod) *
        (n : ℝ)^(w.length - 1) * R^(w.map deg).sum := by
  let X := fun i => TensorAlgebra.lift ℝ N (H i)
  let W := fun i => collectiveLie d n (X i)
  let g := collectiveTuple N n ((R : ℂ)*u)
  let c := fun i => ((R : ℂ)*u)^deg i
  let Y := fun i => collectiveMean (observable (X i)) n
  let M := fun i => phaseCoefficient u (deg i) • Y i
  have hz i : TensorAlgebra.lift ℝ g (H i) = c i • W i :=
    lift_collectiveTuple_homogeneous N n _ (H i).property (hdeg i)
  have htotal := norm_collective_substitution_le N H deg hdeg hs w hn hR hu
  have he (i) : TensorAlgebra.lift ℝ g (H i) + star (TensorAlgebra.lift ℝ g (H i)) =
      ((n : ℝ)*R^deg i) • M i := by
    rw [hz, show W i = ((n : ℂ)*Complex.I) • Y i from collectiveLie_eq_smul_observable (X i) hn, smul_smul,
      hermitianPart_smul _ (isHermitian_collectiveMean (observable_isHermitian (hs i)) n)]
    change _ = _ • (phaseCoefficient u (deg i) • Y i)
    rw [smul_smul]
    congr 1
    dsimp only [c, phaseCoefficient]
    rw [mul_pow, ← Complex.ofReal_pow]
    rw [show (R^deg i : ℝ) * u ^ deg i * ((n : ℂ) * Complex.I) =
      ((n : ℝ)*R^deg i : ℝ) * (Complex.I * u ^ deg i) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  dsimp only at htotal
  rw [show (fun i => TensorAlgebra.lift ℝ g (H i) + star (TensorAlgebra.lift ℝ g (H i))) =
      fun i => ((n : ℝ)*R^deg i) • M i from funext he, symmetrisedMatrixProduct_smul_real,
    product_weight] at htotal
  exact htotal

end Marcinkiewicz.FiniteCutoff
