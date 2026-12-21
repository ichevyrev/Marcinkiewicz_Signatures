module

public import Marcinkiewicz.DensityMatrices
public import Marcinkiewicz.CutoffUpper
import Mathlib.Analysis.LocallyConvex.Separation

/-! # The joint measurement body is the set of density-matrix expectations -/

public section

namespace Marcinkiewicz.FiniteCutoff

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Set Matrix

variable {ι d o : Type*} [Fintype d] [DecidableEq d]

private theorem trace_conjugate (U : unitary (Matrix d d ℂ)) (B : Matrix d d ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U B).trace = B.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- Every eigenvalue of a Hermitian observable is attained by a positive state. -/
theorem exists_density_of_eigenvalue {H : Matrix d d ℂ} (hH : H.IsHermitian) (j : d) :
    ∃ T ∈ densityMatrices d, (H * T).trace.re = hH.eigenvalues j := by
  classical
  let D : Matrix d d ℂ := Matrix.single j j 1
  let U := Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
  have hD : 0 ≤ D := by
    have h : D = star D * D := by
      change D = D.conjTranspose * D
      simp [D, Matrix.conjTranspose_single]
    exact h ▸ star_mul_self_nonneg D
  refine ⟨U D, ⟨?_, ?_⟩, ?_⟩
  · exact star_right_conjugate_nonneg hD _
  · rw [show (U D).trace = D.trace from trace_conjugate _ _]
    simp [D]
  · conv_lhs => rw [hH.spectral_theorem]
    change (U _ * U D).trace.re = _
    rw [← map_mul, trace_conjugate]
    simp [D, Matrix.trace_mul_single]

/-- Matrix order can be tested using real expectations against trace-one states. -/
theorem le_scalar_iff_forall_density {A : Matrix d d ℂ} (hA : A.IsHermitian) (b : ℝ) :
    A ≤ b • 1 ↔ ∀ T ∈ densityMatrices d, (A*T).trace.re ≤ b := by
  constructor
  · intro h T hT
    have hTpos := Matrix.nonneg_iff_posSemidef.mp hT.1
    obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.1
    have hpos : 0 ≤ ((b • (1 : Matrix d d ℂ) - A) * T).trace := by
      rw [hP, ← mul_assoc, Matrix.trace_mul_cycle]
      exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same P).trace_nonneg
    have ht := (Complex.nonneg_iff.mp hpos).1
    simp [sub_mul, Matrix.trace_smul, hT.2] at ht
    exact ht
  · intro hall
    rw [← Algebra.algebraMap_eq_smul_one]
    apply le_algebraMap_of_spectrum_le _ (show IsSelfAdjoint A from hA)
    intro x hx
    obtain ⟨j, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
    obtain ⟨T, hT, he⟩ := exists_density_of_eigenvalue hA j
    exact he ▸ hall T hT

variable [Fintype o]

private theorem integrate_isHermitian (E : Measurement o d) (f : o → ℝ) :
    (E.integrate f).IsHermitian := by
  unfold Measurement.integrate
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact ((Matrix.nonneg_iff_posSemidef.mp (E.nonneg u)).isHermitian.smul (IsSelfAdjoint.all _))

private theorem stateCoords_pairing (E : Measurement o d) (z : o → ι → ℝ)
    (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    (l : (ι → ℝ) →L[ℝ] ℝ) (T : Matrix d d ℂ) :
    l (stateCoords H T) = (E.integrate (fun u => l (z u)) * T).trace.re := by
  have he : stateCoords H T = ∑ u, ((E.effect u * T).trace.re) • z u := by
    ext i
    change (H i * T).trace.re = _
    rw [← hH i]
    simp [Measurement.integrate, Finset.sum_mul, Matrix.trace_smul,
      Finset.sum_apply, mul_comm]
  rw [he, map_sum]
  simp [Measurement.integrate, Finset.sum_mul, Matrix.trace_smul, mul_comm]

/-- The order inequalities from one-site measurements describe exactly the compact
convex image of the density matrices under the original Hermitian family. -/
theorem jointBody_eq_stateCoords_image [Fintype ι] [Nonempty d]
    (E : Measurement o d) (z : o → ι → ℝ) (H : ι → Matrix d d ℂ)
    (hH : ∀ i, E.integrate (fun u => z u i) = H i) :
    E.jointBody z = stateCoords H '' densityMatrices d := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hn
    have hc := (convex_densityMatrices d).linear_image (stateCoords H)
    have hcomp := (isCompact_densityMatrices d).image (continuous_stateCoords H)
    obtain ⟨l, b, hb, hlt⟩ := geometric_hahn_banach_closed_point hc hcomp.isClosed hn
    apply hlt.not_ge (hx l b ?_)
    apply (le_scalar_iff_forall_density (integrate_isHermitian E _) b).mpr
    intro T hT
    rw [← stateCoords_pairing E z H hH]
    exact (hb _ ⟨T, hT, rfl⟩).le
  · rintro _ ⟨T, hT, rfl⟩ l b hb
    rw [stateCoords_pairing E z H hH]
    exact (le_scalar_iff_forall_density (integrate_isHermitian E _) b).mp hb T hT

end Marcinkiewicz.FiniteCutoff
