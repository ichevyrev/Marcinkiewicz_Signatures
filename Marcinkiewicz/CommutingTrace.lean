module

public import Marcinkiewicz.NonnormalLimit
public import Marcinkiewicz.DensityMatrices
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # The trace against a commuting density is a spectral average -/

public section

open Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Marcinkiewicz

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem sum_fibers {M : Type*} [AddCommMonoid M] (w : d → ℝ) (f : d → M) :
    ∑ y ∈ Finset.univ.image w, ∑ i : {j // w j = y}, f i.val = ∑ i, f i := by
  classical
  convert Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image w)
    (fun i hi => Finset.mem_image_of_mem w hi) f using 2 with y
  exact (Finset.sum_subtype _ (by simp) f).symm

private theorem norm_trace_diagonal_le (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) (X : Matrix d d ℂ)
    (hcomm : Commute (Matrix.diagonal (fun i => (w i : ℂ))) X) {R : ℝ}
    (hR : ∀ z ∈ spectrum ℂ X, ‖z‖ ≤ R) :
    ‖(X * Matrix.diagonal (fun i => (w i : ℂ))).trace‖ ≤ (∑ i, w i) * R := by
  classical
  have ht : X.BlockTriangular w := by
    intro i j hij
    have hc := congrArg (fun M : Matrix d d ℂ => M i j) hcomm.eq
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
    apply (mul_eq_zero.mp (show ((w i : ℂ) - w j) * X i j = 0 by linear_combination hc)).resolve_left
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hij.ne')
  let S := Finset.univ.image w
  have hblock (a : ℝ) (ha : a ∈ S) : ∀ z ∈ spectrum ℂ (X.toSquareBlock w a), ‖z‖ ≤ R := by
    intro z hz
    apply hR z
    apply X.mem_spectrum_iff_isRoot_charpoly.mpr
    change Polynomial.eval z X.charpoly = 0
    rw [ht.charpoly X, ← Polynomial.coe_evalRingHom, map_prod]
    exact Finset.prod_eq_zero ha (((X.toSquareBlock w a).mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero)
  have heq : (X * Matrix.diagonal (fun i => (w i : ℂ))).trace =
      ∑ a ∈ S, (a : ℂ) * (X.toSquareBlock w a).trace := by
    change (∑ i, (X * Matrix.diagonal (fun j => (w j : ℂ))) i i) = _
    simp only [Matrix.mul_diagonal]
    rw [← sum_fibers w (fun i => X i i * (w i : ℂ))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change X i.val i.val * (w i.val : ℂ) = a * X i.val i.val
    rw [i.property, mul_comm]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ S, ‖(a : ℂ) * (X.toSquareBlock w a).trace‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, ∑ i : {j // w j = a}, w i.val * R := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      let F := {j // w j = w i}
      have : Nonempty F := ⟨⟨i, rfl⟩⟩
      have hh := norm_normalizedTrace_le_of_spectrum (X.toSquareBlock w (w i)) (hblock _ ha)
      rw [normalizedTrace, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := F))] at hh
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
      calc
        _ ≤ w i * (R * (Fintype.card F : ℝ)) := mul_le_mul_of_nonneg_left hh (hw i)
        _ = ∑ _j : F, w i * R := by simp; ring
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [j.property]
    _ = _ := by simpa only [Finset.sum_mul] using sum_fibers w (fun i => w i * R)

/-- A positive trace-one matrix commuting with X defines a trace bounded
by the spectral radius of X, even when X is nonnormal. -/
theorem norm_trace_mul_le_of_commuting_density {W X : Matrix d d ℂ}
    (hW : W ∈ FiniteCutoff.densityMatrices d) (hWX : Commute W X) {R : ℝ}
    (hR : ∀ z ∈ spectrum ℂ X, ‖z‖ ≤ R) : ‖(X*W).trace‖ ≤ R := by
  let hps := Matrix.nonneg_iff_posSemidef.mp hW.1
  let w := hps.isHermitian.eigenvalues
  let e := Unitary.conjStarAlgAut ℂ _ hps.isHermitian.eigenvectorUnitary
  have hD : e (Matrix.diagonal (fun i => (w i : ℂ))) = W := hps.isHermitian.spectral_theorem.symm
  have hcomm : Commute (Matrix.diagonal (fun i => (w i : ℂ))) (e.symm X) := by
    have h := hWX.map e.symm
    rw [← hD, StarAlgEquiv.symm_apply_apply] at h
    exact h
  have hs : ∑ i, w i = 1 := by
    have h := FiniteCutoff.trace_eq_one_of_mem_densityMatrices d hW
    rw [hps.isHermitian.trace_eq_sum_eigenvalues] at h
    change (∑ i, ((w i : ℝ) : ℂ)) = 1 at h
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  have tr (M : Matrix d d ℂ) : (e M).trace = M.trace := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have h := norm_trace_diagonal_le w hps.eigenvalues_nonneg (e.symm X) hcomm
    (by simpa only [AlgEquiv.spectrum_eq] using hR)
  rw [← tr (_ * _), map_mul, StarAlgEquiv.apply_symm_apply, hD, hs, one_mul] at h
  exact h

end Marcinkiewicz
