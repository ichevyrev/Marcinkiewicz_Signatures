module

public import Marcinkiewicz.SymmetricBody
public import Marcinkiewicz.CollectiveCutoff
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Exact support of sums of observables at independent tensor sites -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix

instance sitesNonempty (d : Type*) [Nonempty d] (n : ℕ) : Nonempty (Sites d n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih => exact inferInstanceAs (Nonempty (Sites d n × d))

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- Add one observable on each tensor factor. -/
noncomputable def siteSum (X : Matrix d d ℂ) (Y : Matrix e e ℂ) : Matrix (d × e) (d × e) ℂ :=
  amplifyLeft d e X + amplifyRight d e Y

theorem siteSum_hermitian {X : Matrix d d ℂ} {Y : Matrix e e ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (siteSum X Y).IsHermitian :=
  (show IsSelfAdjoint X from hX).map (amplifyLeft d e) |>.add
    ((show IsSelfAdjoint Y from hY).map (amplifyRight d e))

omit [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
private theorem transpose_site_kronecker (P : Matrix d d ℂ) (Q : Matrix e e ℂ) :
    (P ⊗ₖ Q).transpose = P.transpose ⊗ₖ Q.transpose := rfl

theorem siteSum_skew_transpose {X : Matrix d d ℂ} {Y : Matrix e e ℂ}
    (hX : X.transpose = -X) (hY : Y.transpose = -Y) :
    (siteSum X Y).transpose = -siteSum X Y := by
  change (X ⊗ₖ 1 + 1 ⊗ₖ Y).transpose = -(X ⊗ₖ 1 + 1 ⊗ₖ Y)
  simp only [Matrix.transpose_add, transpose_site_kronecker, transpose_one, hX, hY]
  change amplifyLeft d e (-X) + amplifyRight d e (-Y) = -(amplifyLeft d e X + amplifyRight d e Y)
  rw [map_neg, map_neg, neg_add]

omit [DecidableEq d] [DecidableEq e] in
theorem kronecker_mem_densityMatrices {T : Matrix d d ℂ} {S : Matrix e e ℂ}
    (hT : T ∈ densityMatrices d) (hS : S ∈ densityMatrices e) :
    T ⊗ₖ S ∈ densityMatrices (d × e) := by
  refine ⟨((Matrix.nonneg_iff_posSemidef.mp hT.1).kronecker (Matrix.nonneg_iff_posSemidef.mp hS.1)).nonneg, ?_⟩
  simp [Matrix.trace_kronecker, trace_eq_one_of_mem_densityMatrices _ hT, trace_eq_one_of_mem_densityMatrices _ hS]

theorem trace_siteSum_product_state (X : Matrix d d ℂ) (Y : Matrix e e ℂ)
    {T : Matrix d d ℂ} {S : Matrix e e ℂ}
    (hT : T ∈ densityMatrices d) (hS : S ∈ densityMatrices e) :
    (siteSum X Y * (T ⊗ₖ S)).trace.re = (X*T).trace.re + (Y*S).trace.re := by
  change ((X ⊗ₖ 1 + 1 ⊗ₖ Y) * (T ⊗ₖ S)).trace.re = _
  rw [add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul,
    Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
    trace_eq_one_of_mem_densityMatrices _ hT, trace_eq_one_of_mem_densityMatrices _ hS]
  simp

/-- Separate eigenstates of the two observables give a product state attaining
the sum of the norms. The triangle inequality gives the matching upper bound. -/
theorem norm_siteSum_eq [Nonempty d] [Nonempty e] {X : Matrix d d ℂ} {Y : Matrix e e ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (htX : X.transpose = -X) (htY : Y.transpose = -Y) :
    ‖siteSum X Y‖ = ‖X‖ + ‖Y‖ := by
  apply le_antisymm ((norm_add_le _ _).trans (add_le_add
    (NonUnitalStarAlgHom.norm_apply_le (amplifyLeft d e) X)
    (NonUnitalStarAlgHom.norm_apply_le (amplifyRight d e) Y)))
  obtain ⟨i, hi⟩ := hX.spectrum_real_eq_range_eigenvalues ▸ norm_mem_spectrum_of_skew_transpose hX htX
  obtain ⟨j, hj⟩ := hY.spectrum_real_eq_range_eigenvalues ▸ norm_mem_spectrum_of_skew_transpose hY htY
  obtain ⟨T, hT, h₁⟩ := exists_density_of_eigenvalue hX i
  obtain ⟨S, hS, h₂⟩ := exists_density_of_eigenvalue hY j
  have hh := siteSum_hermitian hX hY
  have hb := (le_scalar_iff_forall_density hh ‖siteSum X Y‖).mp
    (by simpa only [← Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self _ hh)
    _ (kronecker_mem_densityMatrices hT hS)
  change ‖X‖ + ‖Y‖ ≤ ‖siteSum X Y‖
  simpa only [trace_siteSum_product_state X Y hT hS, h₁, h₂, hi, hj] using hb

end Marcinkiewicz.FiniteCutoff
