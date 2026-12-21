module

public import Marcinkiewicz.LeadingSymbol
public import Marcinkiewicz.QuadraticSquares
public import Marcinkiewicz.Filtration
public import Marcinkiewicz.Scalar

/-! # The quadratic case

A homogeneous polynomial of degree two determines a symmetric coefficient matrix
both for its scalar evaluation and for its symmetrised noncommutative evaluation.
Pointwise nonnegativity makes this matrix positive semidefinite.
-/

public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A] {L : LieSubalgebra ℝ A}

private def matrixCombination {B : Type*} [AddCommGroup B] [Module ℝ B] (f : ι → ι → B) :
    Matrix ι ι ℝ →ₗ[ℝ] B where
  toFun Q := ∑ i, ∑ j, Q i j • f i j
  map_add' P Q := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c Q := by simp [Finset.smul_sum, smul_smul]

private theorem matrixCombination_single {B : Type*} [AddCommGroup B] [Module ℝ B]
    [DecidableEq ι] (f : ι → ι → B) (i j : ι) (c : ℝ) :
    matrixCombination f (Matrix.single i j c) = c • f i j := by
  simp [matrixCombination, Matrix.single, ite_and]

private theorem symmetrised_pair (x y : L) :
    symmetrisedProduct [x,y] = (1/2 : ℝ) • ((x : A) * y + (y : A) * x) := by
  have hp : [x,y].permutations = [[x,y],[y,x]] := by
    simp [List.permutations, List.permutationsAux_cons]
  simp [symmetrisedProduct, hp, lieWordProduct]

/-- A single symmetric matrix gives the ordinary quadratic polynomial and its
symmetrisation in any real associative algebra. -/
theorem exists_symmetric_matrix_of_quadratic (H : ι → L) (q : MvPolynomial ι ℝ)
    (hq : q.IsHomogeneous 2) :
    ∃ Q : Matrix ι ι ℝ, Q.IsHermitian ∧
      (∀ ξ : ι → ℝ, MvPolynomial.eval ξ q = ∑ i, ∑ j, Q i j * (ξ i * ξ j)) ∧
      symmetrisationMap H q = ∑ i, ∑ j, Q i j • ((H i : A) * (H j : A)) := by
  classical
  change ∃ Q : Matrix ι ι ℝ, Q.IsHermitian ∧
    (∀ ξ : ι → ℝ, MvPolynomial.eval ξ q =
      matrixCombination (fun i j => ξ i * ξ j) Q) ∧
    symmetrisationMap H q = matrixCombination (fun i j => (H i : A) * (H j : A)) Q
  induction hq using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, Matrix.isHermitian_zero, by simp, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨P, hP, hp₁, hp₂⟩ := hp
    obtain ⟨Q, hQ, hq₁, hq₂⟩ := hq
    exact ⟨P+Q, hP.add hQ, by simp [hp₁, hq₁], by rw [map_add, map_add, hp₂, hq₂]⟩
  | monomial m c hm =>
    let w := m.toMultiset.toList
    have hw : w.length = 2 := by
      change m.toMultiset.toList.length = 2
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      change m.sum (fun _ n => n) = 2
      simpa [Finsupp.weight_apply] using hm
    obtain ⟨i, j, hw'⟩ := List.length_eq_two.mp hw
    have hm' : (([i,j] : List ι) : Multiset ι).toFinsupp = m := by
      rw [← hw']
      simp [w]
    have he : m = Finsupp.single i 1 + Finsupp.single j 1 := by
      rw [← hm']
      change Multiset.toFinsupp (({i} : Multiset ι) + {j}) = _
      rw [map_add, Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]
    let Q := (c/2) • (Matrix.single i j 1 + Matrix.single j i 1 : Matrix ι ι ℝ)
    have hQ : Q.IsHermitian := by
      change Q.conjTranspose = Q
      simp [Q, add_comm]
    refine ⟨Q, hQ, ?_, ?_⟩
    · intro ξ
      have hmon : MvPolynomial.monomial m c =
          MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X j) := by
        simp [MvPolynomial.X, MvPolynomial.C_mul_monomial, he]
      rw [hmon]
      simp [Q, matrixCombination_single]
      ring
    · have hmon : MvPolynomial.monomial m c =
          c • MvPolynomial.monomial (([i,j] : List ι) : Multiset ι).toFinsupp 1 := by
        simp [hm', MvPolynomial.smul_monomial]
      rw [hmon, map_smul, symmetrisationMap_word]
      simp only [List.map_cons, List.map_nil, symmetrised_pair, Q, map_smul, map_add,
        matrixCombination_single, one_smul, smul_smul]
      congr 1
      ring


/-- Pointwise nonnegativity of the commuting quadratic polynomial yields squares
of real linear combinations of its original Lie factors. -/
theorem exists_half_sum_sq_of_quadratic_nonneg {r : ℕ} (H : Fin r → L)
    (q : MvPolynomial (Fin r) ℝ) (hq : q.IsHomogeneous 2)
    (hpos : ∀ ξ : Fin r → ℝ, 0 ≤ MvPolynomial.eval ξ q) :
    ∃ G : Fin r → L, symmetrisationMap H q = (1/2 : ℝ) • ∑ j, (G j : A)^2 := by
  obtain ⟨Q, hQ, hval, hsym⟩ := exists_symmetric_matrix_of_quadratic H q hq
  have hpsd : Q.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hQ, fun ξ => ?_⟩
    have h := hpos ξ
    rw [hval] at h
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  obtain ⟨G, hG⟩ := exists_half_sum_sq_of_posSemidef L.toSubmodule H Q hpsd
  exact ⟨G, hsym.trans hG⟩

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V]

private theorem lift_zero_lie {x : TensorAlgebra ℝ V}
    (hx : x ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))) :
    TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] ℝ) x = 0 := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem _ hv => obtain ⟨v, rfl⟩ := hv; simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]
  | lie x y _ _ hx hy => simp [LieRing.of_associative_ring_bracket, hx, hy]

private theorem mem_lie_of_mem_first_of_augmentation_zero {x : TensorAlgebra ℝ V}
    (hx : x ∈ 1 ⊔ (LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))).toSubmodule)
    (h0 : TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] ℝ) x = 0) :
    x ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ)) := by
  obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hc
  rw [map_add, AlgHom.commutes, lift_zero_lie hy, add_zero, Algebra.algebraMap_self_apply] at h0
  simpa [h0] using hy

/-- All elements of the second filtration step with vanishing scalar coordinate
admit a linear plus quadratic decomposition on finitely many independent Lie
factors. This includes the degree-zero and degree-one cases. -/
theorem exists_lie_add_homogeneous_quadratic (b : Module.Basis κ ℝ V) (x : TensorAlgebra ℝ V)
    (h0 : b.tensorAlgebra.repr x 1 = 0)
    (hx : x ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))).toSubmodule)^2) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    ∃ (r : ℕ) (H₀ : L) (H : Fin r → L), LinearIndependent ℝ H ∧
      ∃ q : MvPolynomial (Fin r) ℝ, q.IsHomogeneous 2 ∧ x = (H₀ : TensorAlgebra ℝ V) + symmetrisationMap H q := by
  classical
  let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
  let B := Module.Free.chooseBasis ℝ L
  obtain ⟨p, hp, hd⟩ := exists_homogeneous_representative B (k := 1) hx
  obtain ⟨r, f, hf, q, rfl⟩ := p.exists_fin_rename
  let H := fun j => B (f j)
  have hq : q.IsHomogeneous 2 := (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff hf).mp hp
  have hlin : LinearIndependent ℝ H := B.linearIndependent.comp f hf
  have hfirst : x - symmetrisationMap H q ∈ 1 ⊔ L.toSubmodule := by
    simpa only [symmetrisationMap_rename, Function.comp_def, pow_one, H] using hd
  obtain ⟨Q, -, -, hsym⟩ := exists_symmetric_matrix_of_quadratic H q hq
  let aug := TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] ℝ)
  have haug : aug x = 0 := by
    change TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] ℝ) x = 0
    rw [lift_zero_eq_scalar b x, h0, map_zero]
  have hHQ j : aug (H j) = 0 := lift_zero_lie (H j).property
  have hres : x - symmetrisationMap H q ∈ L := by
    apply mem_lie_of_mem_first_of_augmentation_zero hfirst
    change aug (x - symmetrisationMap H q) = 0
    rw [map_sub, haug, hsym]
    simp [hHQ]
  exact ⟨r, ⟨_, hres⟩, H, hlin, q, hq, (sub_add_cancel _ _).symm⟩


/-- Nonnegativity on a neighbourhood of zero implies global nonnegativity
for a homogeneous real polynomial. -/
theorem nonneg_eval_of_nonneg_on_nhds_zero {r m : ℕ} {q : MvPolynomial (Fin r) ℝ}
    (hq : q.IsHomogeneous m) {K : Set (Fin r → ℝ)} (hK : K ∈ nhds 0)
    (hpos : ∀ ξ ∈ K, 0 ≤ MvPolynomial.eval ξ q) (ξ : Fin r → ℝ) : 0 ≤ MvPolynomial.eval ξ q := by
  have hc : Continuous (fun t : ℝ => t • ξ) := continuous_id.smul continuous_const
  have hmap : Filter.Tendsto (fun t : ℝ => t • ξ) (nhds 0) (nhds 0) := by
    simpa using (hc.continuousAt (x := 0)).tendsto
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hmap hK)
  let t := δ / 2
  have htpos : 0 < t := half_pos hδ
  have htK : t • ξ ∈ K := hball (by
    change dist t (0 : ℝ) < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact half_lt_self hδ)
  have he : MvPolynomial.eval (t • ξ) q = t ^ m * MvPolynomial.eval ξ q := by
    change MvPolynomial.eval (fun i => t * ξ i) q = _
    simpa only [Pi.one_apply, pow_one] using eval_weighted_dilation (w := 1) hq t ξ
  exact nonneg_of_mul_nonneg_right (he ▸ hpos _ htK) (pow_pos htpos m)

/-- From a nonnegative quadratic symbol, recover both clauses of the
manuscript's main theorem, including its half-square normalization. -/
theorem quadratic_decomposition_conclusion {r : ℕ} (H₀ : L) (H : Fin r → L)
    (q : MvPolynomial (Fin r) ℝ) (hq : q.IsHomogeneous 2) {x : A}
    (hx : x = (H₀ : A) + symmetrisationMap H q)
    (hpos : ∀ ξ : Fin r → ℝ, 0 ≤ MvPolynomial.eval ξ q) :
    (∃ (s : ℕ) (G₀ : L) (G : Fin s → L), x = (G₀ : A) + (1/2 : ℝ) • ∑ j, (G j : A)^2) ∧
      x ∈ (1 ⊔ L.toSubmodule) ^ 2 := by
  obtain ⟨G, hG⟩ := exists_half_sum_sq_of_quadratic_nonneg H q hq hpos
  rw [hG] at hx
  exact ⟨⟨r, H₀, G, hx⟩, hx ▸ add_smul_sum_sq_mem_filtration_two L.toSubmodule H₀ G (1/2 : ℝ)⟩


/-- If the filtration degree is zero or one, the scalar condition already puts
the entire polynomial in the Lie algebra, and the sum of squares is empty. -/
theorem first_filtration_conclusion (b : Module.Basis κ ℝ V) (x : TensorAlgebra ℝ V)
    (h0 : b.tensorAlgebra.repr x 1 = 0)
    (hx : x ∈ 1 ⊔ (LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))).toSubmodule) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    (∃ (s : ℕ) (H₀ : L) (H : Fin s → L), x = (H₀ : TensorAlgebra ℝ V) +
      (1/2 : ℝ) • ∑ j, (H j : TensorAlgebra ℝ V)^2) ∧ x ∈ (1 ⊔ L.toSubmodule) ^ 2 := by
  let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
  have hz : TensorAlgebra.lift ℝ (0 : V →ₗ[ℝ] ℝ) x = 0 := by rw [lift_zero_eq_scalar b x, h0, map_zero]
  let H₀ : L := ⟨x, mem_lie_of_mem_first_of_augmentation_zero hx hz⟩
  let G : Fin 0 → L := Fin.elim0
  have he : x = (H₀ : TensorAlgebra ℝ V) + (1/2 : ℝ) • ∑ j, (G j : TensorAlgebra ℝ V)^2 := by simp [H₀]
  exact ⟨⟨0, H₀, G, he⟩, he ▸ add_smul_sum_sq_mem_filtration_two L.toSubmodule H₀ G (1/2 : ℝ)⟩

end Marcinkiewicz
