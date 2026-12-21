module

public import Marcinkiewicz.SpectralLower
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Eigenspaces under the operator exponential -/

public section

open NormedSpace

namespace Marcinkiewicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem exp_apply_of_sq_apply_eq_zero (D : E →L[ℂ] E) (x : E)
    (hx : D (D x) = 0) : exp D x = x + D x := by
  let ev := ContinuousLinearMap.apply ℂ E x
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) D).mapL ev
  have hz (n : ℕ) (hn : n ∉ Finset.range 2) :
      ev (((n.factorial : ℂ)⁻¹) • D ^ n) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt (Finset.mem_range.not.mp hn))
    rw [add_comm, pow_add, map_smul]
    change _ • (D ^ m) ((D ^ 2) x) = 0
    simp [sq, hx]
  simpa [ev, Finset.sum_range_succ] using h.unique (hasSum_sum_of_ne_finset_zero hz)

private theorem fixed_nilpotent_vector (D : E →L[ℂ] E) (x : E)
    (hfix : exp D x = x) (k : ℕ) (hk : (D ^ k) x = 0) : D x = 0 := by
  induction k generalizing x with
  | zero => simp [show x = 0 by simpa using hk]
  | succ k ih =>
    have hcomm := (Commute.refl D).exp_left.eq
    have hfix' : exp D (D x) = D x := by
      change ((exp D * D) x) = _
      rw [hcomm]
      change D (exp D x) = _
      rw [hfix]
    have hsq := ih (D x) hfix' (by simpa only [pow_succ, mul_apply_eq_comp] using hk)
    exact add_eq_left.mp ((exp_apply_of_sq_apply_eq_zero D x hsq).symm.trans hfix)

private theorem submodule_le_maxGenEigenspace (f : Module.End ℂ E) (μ : ℂ)
    (W : Submodule ℂ E) (hf : ∀ x ∈ W, f x ∈ W)
    (hone : ∀ c, Module.End.HasEigenvalue (f.restrict hf) c → c = μ) :
    W ≤ f.maxGenEigenspace μ := by
  let g : Module.End ℂ W := f.restrict hf
  have htop : (⊤ : Submodule ℂ W) ≤ g.maxGenEigenspace μ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top g]
    apply iSup_le
    intro c
    by_cases h : g.maxGenEigenspace c = ⊥
    · simp [h]
    · have h' : g.HasUnifEigenvalue c ⊤ := h
      rw [hone c (h'.lt zero_lt_one)]
  intro x hx
  have hm := htop (Submodule.mem_top (R := ℂ) (x := (⟨x, hx⟩ : W)))
  change (⟨x, hx⟩ : W) ∈ Module.End.genEigenspace (f.restrict hf) μ ⊤ at hm
  rwa [Module.End.genEigenspace_restrict] at hm

/-- If the exponential fiber of μ contains no other spectral value, the
operator exponential preserves the μ-eigenspace exactly. -/
theorem eigenspace_exp_of_unique (C : E →L[ℂ] E) (μ : ℂ)
    (hunique : ∀ c ∈ spectrum ℂ C, Complex.exp c = Complex.exp μ → c = μ) :
    Module.End.eigenspace (exp C).toLinearMap (Complex.exp μ) =
      Module.End.eigenspace C.toLinearMap μ := by
  let W := Module.End.eigenspace (exp C).toLinearMap (Complex.exp μ)
  have hW : ∀ x ∈ W, C.toLinearMap x ∈ W := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change (exp C * C) x = _
    rw [(Commute.refl C).exp_left.eq]
    change C (exp C x) = _
    rw [show exp C x = _ from Module.End.mem_eigenspace_iff.mp hx, map_smul]
    rfl
  have hgen : W ≤ Module.End.maxGenEigenspace C.toLinearMap μ := by
    apply submodule_le_maxGenEigenspace C.toLinearMap μ W hW
    intro c hc
    obtain ⟨v, hv⟩ := hc.exists_hasUnifEigenvector
    have hv' : Module.End.HasEigenvector C.toLinearMap c (v : E) := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · exact congrArg Subtype.val hv.apply_eq_smul
      · exact fun hz => hv.2 (Subtype.ext hz)
    apply hunique c
    · rw [ContinuousLinearMap.spectrum_eq]
      exact hv'.hasUnifEigenvalue.mem_spectrum
    · apply smul_left_injective ℂ hv'.2
      exact (exp_apply_eigenvector hv').symm.trans (Module.End.mem_eigenspace_iff.mp v.property)
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let S := algebraMap ℂ (E →L[ℂ] E) μ
  let D := C - S
  have hsplit : exp C = exp S * exp D := by
    rw [← exp_add_of_commute (Algebra.commutes μ D)]
    congr 1
    dsimp [D]
    abel
  have hS : exp S = algebraMap ℂ (E →L[ℂ] E) (Complex.exp μ) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp (algebraMap ℂ _) (continuous_algebraMap ..) μ).symm
  apply le_antisymm
  · intro x hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hgen hx)
    have hpow : (D ^ k) x = 0 := by
      change ((D ^ k).toLinearMap) x = 0
      rw [ContinuousLinearMap.toLinearMap_pow]
      exact hk
    have hfixed : exp D x = x := by
      apply smul_right_injective E (Complex.exp_ne_zero μ)
      have := Module.End.mem_eigenspace_iff.mp hx
      change exp C x = Complex.exp μ • x at this
      rw [hsplit, hS] at this
      exact this
    apply Module.End.mem_eigenspace_iff.mpr
    exact sub_eq_zero.mp (fixed_nilpotent_vector D x hfixed k hpow)
  · intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    by_cases hz : x = 0
    · simp [hz]
    · exact exp_apply_eigenvector (c := μ) ⟨hx, hz⟩

end Marcinkiewicz
