module

public import Marcinkiewicz.CollectiveSymbol
public import Marcinkiewicz.CutoffPolynomial
public import Marcinkiewicz.CutoffTraceModel

/-! # Collective evaluation without dilation

The compact test for the quadratic sign uses homogeneous degree in Lie
factors only. No tensor-degree grading on those factors is needed.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator Topology
attribute [local instance] LieRing.ofAssociativeRing

variable {V d ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- At unit dilation, each Lie factor contributes exactly the phase `n i`. -/
theorem lift_collective_homogeneousPolynomial (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (p : MvPolynomial ι ℝ) {k : ℕ} (hp : p.IsHomogeneous k) {n : ℕ} (hn : 0 < n) :
    TensorAlgebra.lift ℝ (collectiveTuple N n 1) (symmetrisationMap H p) =
      ((n : ℂ)*Complex.I)^k • symmetrisedMatrixPolynomial
        (fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n) p := by
  classical
  let M := fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n
  let z := (n : ℂ)*Complex.I
  have he (i : ι) : TensorAlgebra.lift ℝ (collectiveTuple N n 1) (H i) = z • M i := by
    rw [lift_collectiveTuple_lie N n 1 (H i).property, one_smul]
    exact collectiveLie_eq_smul_observable _ hn
  change _ = z^k • symmetrisedMatrixPolynomial M p
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, smul_add]
  | monomial m c hm =>
    let w := m.toMultiset.toList
    have hw : w.length = k := by
      change m.toMultiset.toList.length = k
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      change m.sum (fun _ n => n) = k
      simpa [Finsupp.weight_apply] using hm
    have hmon : MvPolynomial.monomial m c = c • MvPolynomial.monomial (w : Multiset ι).toFinsupp 1 := by
      simp [w, MvPolynomial.smul_monomial]
    rw [hmon, map_smul, map_smul, map_smul, symmetrisationMap_word, symmetrisedMatrixPolynomial_word,
      lift_symmetrisedProduct, funext he, symmetrisedMatrixProduct_smul M (fun _ => z)]
    simp only [List.map_const', List.prod_replicate, hw, smul_comm c]

theorem meanTensorDensity_commute_lift_collectiveTuple [Nonempty d] (ν : Measure (densityMatrices d))
    [IsProbabilityMeasure ν] (hν : ∀ u, MeasurePreserving (conjDensity u) ν ν)
    (N : V →ₗ[ℝ] Matrix d d ℂ) (n : ℕ) (s : ℂ) (a : TensorAlgebra ℝ V) :
    Commute (meanTensorDensity ν n) (TensorAlgebra.lift ℝ (collectiveTuple N n s) a) := by
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _ |>.symm
  | ι v =>
    rw [TensorAlgebra.lift_ι_apply]
    exact meanTensorDensity_commute_collective ν hν n (s • N v)
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb

/-- The intensive linear Lie term remaining after degree-two normalisation
vanishes uniformly in operator norm. -/
theorem tendsto_norm_inv_smul_collectiveMean (X : Matrix d d ℂ) :
    Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹ • collectiveMean X n‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖X‖) atTop (𝓝 0) by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using hinv.mul_const ‖X‖)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_collectiveMean_le _ _

end Marcinkiewicz.FiniteCutoff
