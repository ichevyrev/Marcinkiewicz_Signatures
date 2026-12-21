module

public import Marcinkiewicz.JointBody
public import Marcinkiewicz.CutoffBody
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # The norm support body for purely imaginary Hermitian observables

A Hermitian matrix with skew transpose has symmetric spectrum. The maximum
of its expectation over density matrices equals its operator norm, and the
minimum equals its negative. This identifies the joint expectation body in
real coordinates by a norm inequality in every direction.
-/

public section

namespace Marcinkiewicz.FiniteCutoff

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Pointwise
open Matrix Set

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Nonempty d]

/-- For a Hermitian observable with skew transpose, the positive norm is a spectral value. -/
theorem norm_mem_spectrum_of_skew_transpose {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (ht : H.transpose = -H) : ‖H‖ ∈ spectrum ℝ H := by
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum H (show IsSelfAdjoint H from hH) with h | h
  · exact h
  have he : spectrum ℝ (-H) = spectrum ℝ H := by
    rw [← ht, ← spectrum.preimage_algebraMap ℂ, Matrix.spectrum_transpose, spectrum.preimage_algebraMap]
  have hn : ‖H‖ ∈ -(spectrum ℝ H) := h
  rwa [spectrum.neg_eq, he] at hn

private theorem lin_eval [DecidableEq ι] {x : ι → ℝ} (l : (ι → ℝ) →L[ℝ] ℝ) :
    l x = ∑ i, x i * l (Pi.single i 1) := by
  classical
  have he : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [he, map_sum]
  simp

/-- Exact support of the real expectation body for a skew-transpose Hermitian tuple. -/
theorem mem_stateCoords_image_iff_norm (H : ι → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian)
    (ht : ∀ i, (H i).transpose = -H i) (x : ι → ℝ) :
    x ∈ stateCoords H '' densityMatrices d ↔
      ∀ a : ι → ℝ, |∑ i, a i * x i| ≤ ‖∑ i, a i • H i‖ := by
  classical
  let A (a : ι → ℝ) := ∑ i, a i • H i
  have hHerm (a : ι → ℝ) : (A a).IsHermitian := by
    change (A a).conjTranspose = A a
    simp only [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun M => a i • M) (hH i)
  have htA (a : ι → ℝ) : (A a).transpose = -A a := by
    simp [A, Matrix.transpose_sum, Matrix.transpose_smul, ht, Finset.sum_neg_distrib]
  have hpair (a : ι → ℝ) (T : Matrix d d ℂ) :
      ∑ i, a i * stateCoords H T i = (A a * T).trace.re := by
    simp [stateCoords, A, Finset.sum_mul, Matrix.trace_smul]
  constructor
  · rintro ⟨T, hT, rfl⟩ a
    rw [hpair, abs_le]
    have hb (b : ι → ℝ) : (A b * T).trace.re ≤ ‖A b‖ :=
      (le_scalar_iff_forall_density (hHerm b) _).mp
        (by simpa only [← Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self (A b) (hHerm b)) T hT
    have hneg : A (-a) = -A a := by simp [A, neg_smul, Finset.sum_neg_distrib]
    refine ⟨?_, hb a⟩
    have h := hb (-a)
    rw [hneg, neg_mul, Matrix.trace_neg, Complex.neg_re, norm_neg] at h
    linarith
  · intro hx
    by_contra hn
    obtain ⟨l, b, hb, hlt⟩ := geometric_hahn_banach_closed_point
      ((convex_densityMatrices d).linear_image (stateCoords H))
      (((isCompact_densityMatrices d).image (continuous_stateCoords H)).isClosed) hn
    let a (i : ι) := l (Pi.single i 1)
    have hlin (y : ι → ℝ) : l y = ∑ i, a i * y i := by
      simpa only [a, mul_comm] using (lin_eval (x := y) l)
    obtain ⟨j, hj⟩ := (hHerm a).spectrum_real_eq_range_eigenvalues ▸
      norm_mem_spectrum_of_skew_transpose (hHerm a) (htA a)
    obtain ⟨T, hT, hEq⟩ := exists_density_of_eigenvalue (hHerm a) j
    have hTb := hb _ ⟨T, hT, rfl⟩
    rw [hlin, hpair, hEq, hj] at hTb
    rw [hlin] at hlt
    exact (hlt.trans_le ((le_abs_self _).trans (hx a))).not_gt hTb

end Marcinkiewicz.FiniteCutoff
