module

public import Marcinkiewicz.CollectiveHomogeneous
public import Marcinkiewicz.SkewSpectral

/-! # The compact test of a linear plus quadratic cumulant -/

public section

namespace Marcinkiewicz.FiniteCutoff

open Filter MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology Pointwise
attribute [local instance] LieRing.ofAssociativeRing

variable {V d ι κ Ω : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d]

/-- Every compact test remains skew on the tensor-power generators. -/
theorem collectiveTuple_one_skew (N : V →ₗ[ℝ] Matrix d d ℂ) (hN : ∀ v, (N v).conjTranspose = -N v)
    (n : ℕ) (v : V) : (collectiveTuple N n 1 v).conjTranspose = -collectiveTuple N n 1 v := by
  change star (collectiveLie d n ((1 : ℂ) • N v)) = -collectiveLie d n ((1 : ℂ) • N v)
  rw [one_smul, ← collectiveLie_star, show star (N v) = -N v from hN v, map_neg]

/-- The intensive linear term and the negative symmetric quadratic term give the
exact positive rescaling of the original compact matrix evaluation. -/
theorem normalized_lift_quadratic (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H₀ : LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (range (TensorAlgebra.ι ℝ)))
    (q : MvPolynomial ι ℝ) (hq : q.IsHomogeneous 2) {n : ℕ} (hn : 0 < n) :
    (((n : ℝ)⁻¹)^2 : ℝ) • TensorAlgebra.lift ℝ (collectiveTuple N n 1)
      ((H₀ : TensorAlgebra ℝ V) + symmetrisationMap H q) =
      (-1 : ℂ) • symmetrisedMatrixPolynomial
        (fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) n) q +
      (n : ℝ)⁻¹ • collectiveMean (TensorAlgebra.lift ℝ N H₀) n := by
  rw [map_add, smul_add, lift_collective_homogeneousPolynomial N H q hq hn,
    lift_collectiveTuple_lie N n 1 H₀.property, one_smul, add_comm]
  congr 1
  · rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
  · rw [collectiveMean, smul_smul, pow_two]

/-- Scaling by a nonnegative real preserves the closed left spectral half-plane. -/
theorem spectralAbscissa_smul_nonpos [Nonempty d] (B : Matrix d d ℂ)
    (hB : sSup (Complex.re '' spectrum ℂ B) ≤ 0) {s : ℝ} (hs : 0 ≤ s) :
    sSup (Complex.re '' spectrum ℂ (s • B)) ≤ 0 := by
  obtain ⟨z, hz, he⟩ := (isGreatest_sSup_matrix_spectrum (s • B) Complex.continuous_re).1
  obtain ⟨v, hv, -⟩ := (isGreatest_sSup_matrix_spectrum B Complex.continuous_re).1
  rw [← Complex.coe_smul, spectrum.smul_eq_smul _ _ ⟨v,hv⟩] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [← he]
  change ((s : ℂ)*w).re ≤ 0
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hs (((isGreatest_sSup_matrix_spectrum B Complex.continuous_re).2 ⟨w,hw,rfl⟩).trans hB)

end Marcinkiewicz.FiniteCutoff
