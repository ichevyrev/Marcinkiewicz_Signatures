module

public import Marcinkiewicz.SpectralUpper
public import Marcinkiewicz.Symmetrisation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.NoncommRing

/-! # Dimension-independent trace-dual product estimates

Moving the adjoint of the last generator past the preceding factors accounts
for the error between the trace-dual product and the product of Hermitian
parts. The number of commutator contributions is bounded by the number of
pairs of positions in the word.
-/

public section

namespace Marcinkiewicz

open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {d ι : Type*} [Fintype d] [DecidableEq d]

@[simp] theorem traceDualOne_one : traceDualOne (1 : Module.End ℂ (Matrix d d ℂ)) = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  rw [← trace_eq_traceDualOne_mul, one_mul]
  rfl

theorem traceDualOne_mul_matrixAction (C : Module.End ℂ (Matrix d d ℂ)) (Z : Matrix d d ℂ) :
    traceDualOne (C * matrixAction Z) = traceDualOne C * Z + star Z * traceDualOne C := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  rw [← trace_eq_traceDualOne_mul, Module.End.mul_apply, trace_eq_traceDualOne_mul C,
    matrixAction_apply, mul_add, add_mul, Matrix.trace_add, Matrix.trace_add, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle', Matrix.mul_assoc (star Z)]
  rfl

private theorem list_prod_nonneg (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (w : List ι) :
    0 ≤ (w.map a).prod := List.prod_nonneg (fun _ hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact ha i)

private theorem list_norm_product_le [Nonempty d] (S : ι → Matrix d d ℂ) (a : ι → ℝ)
    (hS : ∀ i, ‖S i‖ ≤ a i) (w : List ι) : ‖(w.map S).prod‖ ≤ (w.map a).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul (hS i) ih (norm_nonneg _) ((norm_nonneg _).trans (hS i)))

/-- Leibniz's rule controls the commutator with an ordered product from the
commutator with each individual factor. -/
theorem norm_commutator_list_product_le [Nonempty d] (U : Matrix d d ℂ) (S : ι → Matrix d d ℂ)
    (a : ι → ℝ) (hS : ∀ i, ‖S i‖ ≤ a i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcomm : ∀ i, ‖U * S i - S i * U‖ ≤ δ * a i) (w : List ι) :
    ‖U * (w.map S).prod - (w.map S).prod * U‖ ≤ w.length * δ * (w.map a).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    let P := (w.map S).prod
    have e : U * (S i * P) - (S i * P) * U =
        (U * S i - S i * U) * P + S i * (U * P - P * U) := by noncomm_ring
    have ha i := (norm_nonneg _).trans (hS i)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [e]
    calc
      _ ≤ ‖U * S i - S i * U‖ * ‖P‖ + ‖S i‖ * ‖U * P - P * U‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (δ * a i) * (w.map a).prod + a i * (w.length * δ * (w.map a).prod) :=
        add_le_add (mul_le_mul (hcomm i) (list_norm_product_le S a hS w) (norm_nonneg _) (mul_nonneg hδ (ha i)))
          (mul_le_mul (hS i) ih (norm_nonneg _) (ha i))
      _ = _ := by ring


/-- Any permutation of a word in almost commuting matrices costs at most one
commutator for each pair of positions, with the other factors controlled by
their individual norm bounds. -/
theorem norm_product_sub_of_perm_le [Nonempty d] (S : ι → Matrix d d ℂ) (a : ι → ℝ)
    (hS : ∀ i, ‖S i‖ ≤ a i) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ i j, ‖S i * S j - S j * S i‖ ≤ ε * a i * a j)
    {u v : List ι} (hp : u.Perm v) :
    ‖(u.map S).prod - (v.map S).prod‖ ≤ (u.length.choose 2 : ℝ) * ε * (u.map a).prod := by
  have ha i := (norm_nonneg _).trans (hS i)
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hp.length_eq.symm
    simp [hv]
  | cons i u ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (hp.subset List.mem_cons_self)
    have hperm : u.Perm (l ++ r) := (hp.trans List.perm_middle).cons_inv
    let P := (u.map S).prod
    let L := (l.map S).prod
    let R := (r.map S).prod
    have e : S i * P - L * (S i * R) =
        S i * (P - L*R) + (S i * L - L * S i) * R := by noncomm_ring
    have h₁ : ‖P - L * R‖ ≤ (u.length.choose 2 : ℝ) * ε * (u.map a).prod := by
      simpa only [List.map_append, List.prod_append] using ih hperm
    have h₂ := norm_commutator_list_product_le (S i) S a hS (mul_nonneg hε (ha i)) (hc i) l
    have hlen : l.length ≤ u.length := by simp [hperm.length_eq]
    have hprod : (l.map a).prod * (r.map a).prod = (u.map a).prod := by
      simpa only [List.map_append, List.prod_append] using (hperm.map a).prod_eq.symm
    simp only [List.map_cons, List.map_append, List.prod_append, List.prod_cons, List.length_cons]
    rw [show (u.map S).prod = P from rfl, show (l.map S).prod = L from rfl,
      show (r.map S).prod = R from rfl, e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    calc
      _ ≤ a i * ((u.length.choose 2 : ℝ) * ε * (u.map a).prod) +
            (l.length * (ε * a i) * (l.map a).prod) * (r.map a).prod :=
        add_le_add (mul_le_mul (hS i) h₁ (norm_nonneg _) (ha i))
          (mul_le_mul h₂ (list_norm_product_le S a hS r) (norm_nonneg _) (by
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hε (ha i))) (list_prod_nonneg _ ha l)))
      _ = a i * ((u.length.choose 2 : ℝ) * ε * (u.map a).prod) +
            l.length * (ε * a i) * (u.map a).prod := by rw [← hprod]; ring
      _ ≤ a i * ((u.length.choose 2 : ℝ) * ε * (u.map a).prod) +
            u.length * (ε * a i) * (u.map a).prod := by
        gcongr
        · exact list_prod_nonneg _ ha u
        · exact mul_nonneg hε (ha i)
      _ = _ := by rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; ring

/-- Only the two signed commutators with the first factor adjointed are needed
to commute it past the Hermitian part of the second factor. -/
theorem norm_commutator_hermitianPart_le (U Z : Matrix d d ℂ) {a b : ℝ}
    (h₁ : ‖star U * Z - Z * star U‖ ≤ a)
    (h₂ : ‖star U * star Z - star Z * star U‖ ≤ b) :
    ‖star U * (Z + star Z) - (Z + star Z) * star U‖ ≤ a + b := by
  rw [mul_add, add_mul, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)


/-- Complex dilations of skew-Hermitian generators preserve the commutator
estimate up to the two scalar moduli and the two terms in a Hermitian part. -/
theorem norm_commutator_smul_skew_hermitianPart_le (U W : Matrix d d ℂ)
    (hU : star U = -U) (hW : star W = -W) (a b : ℂ) :
    ‖star (a • U) * (b • W + star (b • W)) -
      (b • W + star (b • W)) * star (a • U)‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖U*W - W*U‖ := by
  have he (c t : ℂ) : (c • U) * (t • W) - (t • W) * (c • U) =
      (c*t) • (U*W - W*U) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm t c]
  rw [star_smul, star_smul, hU, hW, smul_neg, smul_neg, ← neg_smul, ← sub_eq_add_neg,
    ← sub_smul, he, norm_smul, norm_mul, norm_neg, norm_star]
  have hb : ‖b - star b‖ ≤ 2 * ‖b‖ := by simpa [two_mul] using norm_sub_le b (star b)
  calc
    _ ≤ ‖a‖ * (2 * ‖b‖) * ‖U*W-W*U‖ := by gcongr
    _ = _ := by ring

/-- Adjoining a primitive multiplies the norm of the trace-dual matrix by at
most twice the operator norm of the corresponding generator. -/
theorem norm_traceDualOne_mul_matrixAction_le (C : Module.End ℂ (Matrix d d ℂ)) (Z : Matrix d d ℂ) :
    ‖traceDualOne (C * matrixAction Z)‖ ≤ ‖traceDualOne C‖ * (2 * ‖Z‖) := by
  rw [traceDualOne_mul_matrixAction]
  calc
    _ ≤ ‖traceDualOne C‖ * ‖Z‖ + ‖star Z‖ * ‖traceDualOne C‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
    _ = _ := by rw [norm_star]; ring

theorem norm_traceDualOne_word_le [Nonempty d] (Z : ι → Matrix d d ℂ) (w : List ι) :
    ‖traceDualOne (w.map (fun i => matrixAction (Z i))).prod‖ ≤ (w.map (fun i => 2 * ‖Z i‖)).prod := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    exact (norm_traceDualOne_mul_matrixAction_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (by positivity))


/-- The order error for a word is bounded by one commutator contribution
for each pair of positions. The individual radii may depend on the letter. -/
theorem norm_traceDualOne_word_sub_prod_le [Nonempty d] (Z : ι → Matrix d d ℂ)
    (a : ι → ℝ) (ha : ∀ i, 2 * ‖Z i‖ ≤ a i) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ i j, ‖star (Z i) * (Z j + star (Z j)) - (Z j + star (Z j)) * star (Z i)‖ ≤
      ε * a i * a j) (w : List ι) :
    ‖traceDualOne (w.map (fun i => matrixAction (Z i))).prod -
      (w.map (fun i => Z i + star (Z i))).prod‖ ≤
        (w.length.choose 2 : ℝ) * ε * (w.map a).prod := by
  let S := fun i => Z i + star (Z i)
  have ha0 i : 0 ≤ a i := (by positivity : 0 ≤ 2 * ‖Z i‖).trans (ha i)
  have hS i : ‖S i‖ ≤ a i := (norm_add_le _ _).trans (by simpa [two_mul] using ha i)
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    let P := (w.map S).prod
    let D := traceDualOne (w.map (fun j => matrixAction (Z j))).prod
    have e : D * Z i + star (Z i) * D - P * S i =
        ((D-P) * Z i + star (Z i) * (D-P)) + (star (Z i) * P - P * star (Z i)) := by
      dsimp only [S]
      noncomm_ring
    have h1 : ‖(D-P) * Z i + star (Z i) * (D-P)‖ ≤
        (w.length.choose 2 : ℝ) * ε * (w.map a).prod * a i := by
      calc
        _ ≤ ‖D-P‖ * ‖Z i‖ + ‖star (Z i)‖ * ‖D-P‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
        _ = ‖D-P‖ * (2 * ‖Z i‖) := by rw [norm_star]; ring
        _ ≤ _ := mul_le_mul ih (ha i) (by positivity) (by
          exact mul_nonneg (by positivity) (list_prod_nonneg _ ha0 w))
    have h2 := norm_commutator_list_product_le (star (Z i)) S a hS (mul_nonneg hε (ha0 i)) (hc i) w
    change ‖traceDualOne ((w ++ [i]).map (fun i => matrixAction (Z i))).prod -
      ((w ++ [i]).map S).prod‖ ≤ _
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, traceDualOne_mul_matrixAction, List.length_append, List.length_singleton]
    rw [show traceDualOne (w.map (fun i => matrixAction (Z i))).prod = D from rfl,
      show (w.map S).prod = P from rfl, e]
    apply (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    ring


/-- Symmetric substitution of matrix entries into a labelled monomial. -/
@[expose] noncomputable def symmetrisedMatrixProduct (Z : ι → Matrix d d ℂ) (w : List ι) : Matrix d d ℂ :=
  (w.length.factorial : ℝ)⁻¹ • (w.permutations.map (fun v => (v.map Z).prod)).sum

theorem norm_list_sum_sub_sum_le {B : Type*} [NormedAddCommGroup B] {D P : ι → B}
    {e : ℝ} (s : List ι) (h : ∀ i ∈ s, ‖D i - P i‖ ≤ e) :
    ‖(s.map D).sum - (s.map P).sum‖ ≤ s.length * e := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (h i (by simp))
      (ih (fun j hj => h j (by simp [hj])))).trans_eq (by ring))


/-- Symmetrisation preserves the product of individual norm bounds. -/
theorem norm_symmetrisedMatrixProduct_le [Nonempty d] (M : ι → Matrix d d ℂ) (a : ι → ℝ)
    (ha : ∀ i, ‖M i‖ ≤ a i) (w : List ι) :
    ‖symmetrisedMatrixProduct M w‖ ≤ (w.map a).prod := by
  let D := fun v : List ι => (v.map M).prod
  have he (v : List ι) (hv : v ∈ w.permutations) : ‖D v - 0‖ ≤ (w.map a).prod := by
    simpa only [D, sub_zero, ((List.perm_of_mem_permutations hv).map a).prod_eq] using
      list_norm_product_le M a ha v
  have hh := norm_list_sum_sub_sum_le (D := D) (P := fun _ => 0) w.permutations he
  simp only [List.map_const', List.sum_replicate, List.length_permutations, nsmul_zero, sub_zero] at hh
  rw [symmetrisedMatrixProduct, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero _) _)

/-- The trace-dual construction as a complex-linear map. -/
@[expose] def traceDualOneLinear : Module.End ℂ (Matrix d d ℂ) →ₗ[ℂ] Matrix d d ℂ where
  toFun := traceDualOne
  map_add' C D := by ext; simp [traceDualOne]
  map_smul' a C := by ext; simp [traceDualOne]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]


/-- Ordinary tensor evaluation commutes exactly with permutation averages. -/
theorem lift_symmetrisedProduct
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (w : List ι) :
    TensorAlgebra.lift ℝ N (symmetrisedProduct (w.map H)) =
      symmetrisedMatrixProduct (fun i => TensorAlgebra.lift ℝ N (H i)) w := by
  rw [symmetrisedProduct, symmetrisedMatrixProduct, map_smul, map_list_sum, List.length_map,
    ← List.map_permutations]
  congr 1
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  change TensorAlgebra.lift ℝ N (lieWordProduct (v.map H)) = _
  clear ‹v ∈ w.permutations›
  induction v with
  | nil => simp [lieWordProduct]
  | cons i v ih =>
    change TensorAlgebra.lift ℝ N ((H i : TensorAlgebra ℝ V) * lieWordProduct (v.map H)) = _
    rw [map_mul, ih]
    rfl

/-- Passing a symmetrised primitive word through the two-sided action and taking
its trace dual averages the trace-dual products of its matrix generators. -/
theorem traceDualOne_symmetrisedProduct
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (w : List ι) :
    traceDualOne (tensorMatrixAction N (symmetrisedProduct (w.map H))) =
      (w.length.factorial : ℝ)⁻¹ • (w.permutations.map (fun v => traceDualOne
        (v.map (fun i => matrixAction (TensorAlgebra.lift ℝ N (H i)))).prod)).sum := by
  let L := (traceDualOneLinear (d := d)).restrictScalars ℝ
  change L (tensorMatrixAction N (symmetrisedProduct (w.map H))) = _
  rw [symmetrisedProduct, map_smul, map_smul, List.length_map, ← List.map_permutations,
    map_list_sum, map_list_sum]
  congr 1
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  change L (tensorMatrixAction N (lieWordProduct (v.map H))) = _
  apply congrArg traceDualOne
  clear ‹v ∈ w.permutations›
  induction v with
  | nil => simp [lieWordProduct]
  | cons i v ih =>
    change tensorMatrixAction N ((H i : TensorAlgebra ℝ V) * lieWordProduct (v.map H)) = _
    rw [map_mul, tensorMatrixAction_liePolynomial N (H i).property, ih]
    rfl

/-- Dimension-independent commutator bound for the trace-dual matrix of a
symmetrised primitive word, uniform over the permutations in its average. -/
theorem norm_traceDualOne_symmetrisedProduct_sub_le [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (a : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ i, 2 * ‖TensorAlgebra.lift ℝ N (H i)‖ ≤ a i)
    (hc : let Z := fun i => TensorAlgebra.lift ℝ N (H i)
      ∀ i j, ‖star (Z i) * (Z j + star (Z j)) - (Z j + star (Z j)) * star (Z i)‖ ≤ ε * a i * a j)
    (w : List ι) :
    let Z := fun i => TensorAlgebra.lift ℝ N (H i)
    ‖traceDualOne (tensorMatrixAction N (symmetrisedProduct (w.map H))) -
      symmetrisedMatrixProduct (fun i => Z i + star (Z i)) w‖ ≤
        (w.length.choose 2 : ℝ) * ε * (w.map a).prod := by
  let Z := fun i => TensorAlgebra.lift ℝ N (H i)
  let D := fun v : List ι => traceDualOne (v.map (fun i => matrixAction (Z i))).prod
  let P := fun v : List ι => (v.map (fun i => Z i + star (Z i))).prod
  let e := (w.length.choose 2 : ℝ) * ε * (w.map a).prod
  have he (v : List ι) (hv : v ∈ w.permutations) : ‖D v - P v‖ ≤ e := by
    have hp := List.perm_of_mem_permutations hv
    simpa only [e, hp.length_eq, (hp.map a).prod_eq] using
      norm_traceDualOne_word_sub_prod_le Z a ha hε hc v
  have hsum := norm_list_sum_sub_sum_le w.permutations he
  rw [List.length_permutations] at hsum
  change ‖traceDualOne (tensorMatrixAction N (symmetrisedProduct (w.map H))) -
    symmetrisedMatrixProduct (fun i => Z i + star (Z i)) w‖ ≤ e
  rw [traceDualOne_symmetrisedProduct, symmetrisedMatrixProduct, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero _) e)


/-- After inserting the homogeneous cutoff bounds for the generators and their
commutators, the symmetrisation error loses a full power of `n` and retains
the total tensor degree in the dilation `R`. -/
theorem norm_traceDualOne_symmetrisedProduct_sub_le_scaled [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (deg : ι → ℕ) (a : ι → ℝ) {ε n R : ℝ} (hε : 0 ≤ ε) (hn : 0 < n)
    (ha : ∀ i, 2 * ‖TensorAlgebra.lift ℝ N (H i)‖ ≤ n * R ^ deg i * a i)
    (hc : let Z := fun i => TensorAlgebra.lift ℝ N (H i)
      ∀ i j, ‖star (Z i) * (Z j + star (Z j)) - (Z j + star (Z j)) * star (Z i)‖ ≤
        ε * n * R ^ (deg i + deg j) * a i * a j)
    (w : List ι) :
    let Z := fun i => TensorAlgebra.lift ℝ N (H i)
    ‖traceDualOne (tensorMatrixAction N (symmetrisedProduct (w.map H))) -
      symmetrisedMatrixProduct (fun i => Z i + star (Z i)) w‖ ≤
        ((w.length.choose 2 : ℝ) * ε * (w.map a).prod) *
          n ^ (w.length - 1) * R ^ (w.map deg).sum := by
  let Z := fun i => TensorAlgebra.lift ℝ N (H i)
  let A := fun i => n * R ^ deg i * a i
  have hc' (i j) : ‖star (Z i) * (Z j + star (Z j)) - (Z j + star (Z j)) * star (Z i)‖ ≤
      ε / n * A i * A j := by
    refine (hc i j).trans_eq ?_
    dsimp [A]
    rw [pow_add]
    field_simp
  have h := norm_traceDualOne_symmetrisedProduct_sub_le N H A (div_nonneg hε hn.le) ha hc' w
  have prod (v : List ι) : (v.map A).prod = n^v.length * R^(v.map deg).sum * (v.map a).prod := by
    induction v with
    | nil => simp
    | cons i v ih => simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons,
        ih, pow_succ, pow_add, A]; ring
  apply h.trans_eq
  rw [prod]
  cases w with
  | nil => simp
  | cons i w =>
    simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]
    field_simp


/-- The commutator estimate for homogeneous skew-Hermitian cutoff generators.
Only the norms of the undilated generators and their Lie brackets enter the
constant. Scalar phases may vary from one generator to another. -/
theorem norm_traceDualOne_symmetrisedProduct_sub_le_of_skew [Nonempty d]
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (deg : ι → ℕ) (W : ι → Matrix d d ℂ) (c : ι → ℂ) (a : ι → ℝ)
    {K n R : ℝ} (hK : 0 ≤ K) (hn : 0 < n)
    (hz : ∀ i, TensorAlgebra.lift ℝ N (H i) = c i • W i)
    (hs : ∀ i, star (W i) = -W i) (hphase : ∀ i, ‖c i‖ = R ^ deg i)
    (hW : ∀ i, 2 * ‖W i‖ ≤ n * a i)
    (hbracket : ∀ i j, 2 * ‖W i * W j - W j * W i‖ ≤ K * n * a i * a j)
    (w : List ι) :
    let Z := fun i => TensorAlgebra.lift ℝ N (H i)
    ‖traceDualOne (tensorMatrixAction N (symmetrisedProduct (w.map H))) -
      symmetrisedMatrixProduct (fun i => Z i + star (Z i)) w‖ ≤
        ((w.length.choose 2 : ℝ) * K * (w.map a).prod) *
          n ^ (w.length - 1) * R ^ (w.map deg).sum := by
  apply norm_traceDualOne_symmetrisedProduct_sub_le_scaled N H deg a hK hn
  · intro i
    rw [hz, norm_smul, ← hphase]
    calc
      _ = ‖c i‖ * (2 * ‖W i‖) := by ring
      _ ≤ ‖c i‖ * (n * a i) := mul_le_mul_of_nonneg_left (hW i) (norm_nonneg _)
      _ = _ := by ring
  · intro Z i j
    simp only [Z, hz]
    refine (norm_commutator_smul_skew_hermitianPart_le _ _ (hs i) (hs j) (c i) (c j)).trans ?_
    calc
      _ = (‖c i‖ * ‖c j‖) * (2 * ‖W i * W j - W j * W i‖) := by ring
      _ ≤ (‖c i‖ * ‖c j‖) * (K * n * a i * a j) :=
        mul_le_mul_of_nonneg_left (hbracket i j) (by positivity)
      _ = _ := by rw [pow_add, hphase, hphase]; ring

end Marcinkiewicz
