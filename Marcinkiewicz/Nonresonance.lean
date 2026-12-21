module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Generic spectral nonresonance of polynomial matrix families

For a polynomial matrix vanishing at zero and a fixed nonzero shift, the
resultant of its characteristic polynomial and its translate witnesses that
only finitely many parameter values can produce a resonance.
-/

public section

namespace Marcinkiewicz

open Polynomial

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- At only finitely many complex parameters can two eigenvalues of a polynomial
matrix family vanishing at zero differ by a given nonzero complex number. -/
theorem finite_spectral_resonances (P : Matrix d d ℂ[X])
    (hP : P.map (evalRingHom 0) = 0) {δ : ℂ} (hδ : δ ≠ 0) :
    Set.Finite {r : ℂ | ∃ z ∈ spectrum ℂ (P.map (evalRingHom r)),
      z + δ ∈ spectrum ℂ (P.map (evalRingHom r))} := by
  let m := Fintype.card d
  let R := P.charpoly.resultant (P.charpoly.taylor (C δ)) m m
  have special (r : ℂ) : R.eval r =
      (P.map (evalRingHom r)).charpoly.resultant
        ((P.map (evalRingHom r)).charpoly.taylor δ) m m := by
    dsimp [R]
    rw [← coe_evalRingHom, ← resultant_map_map, map_taylor, ← Matrix.charpoly_map]
    rw [coe_evalRingHom, eval_C]
  have hR : R ≠ 0 := by
    intro hz
    have h := special 0
    rw [hz, eval_zero, hP, Matrix.charpoly_zero, resultant_X_pow_left] at h
    · apply pow_ne_zero m (pow_ne_zero m hδ)
      simpa [coeff_zero_eq_eval_zero, taylor_eval, m] using h.symm
    · simp [m]
  apply (finite_setOfPred_isRoot hR).subset
  rintro r ⟨z, hz, hz'⟩
  have h₁ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  have h₂ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz'
  let f := (P.map (evalRingHom r)).charpoly
  have hfg : ¬ IsCoprime f (f.taylor δ) := by
    rintro ⟨a, b, hab⟩
    have hh := congrArg (eval z) hab
    simp only [eval_add, eval_mul, taylor_eval, eval_one] at hh
    change f.eval z = 0 at h₁
    change f.eval (z + δ) = 0 at h₂
    simp [h₁, h₂] at hh
  change R.eval r = 0
  rw [special]
  change f.resultant (f.taylor δ) m m = 0
  have hd : f.natDegree = m := Matrix.charpoly_natDegree_eq_dim _
  have ht : (f.taylor δ).natDegree = m := (natDegree_taylor _ _).trans hd
  have hres : resultant f (f.taylor δ) = 0 :=
    resultant_eq_zero_iff.mpr ⟨Or.inl (Matrix.charpoly_monic _).ne_zero, hfg⟩
  simpa only [hd, ht] using hres

/-- On a dense set of real parameters, the spectrum avoids every difference
in a prescribed countable set of nonzero complex shifts. -/
theorem dense_spectral_nonresonance (P : Matrix d d ℂ[X])
    (hP : P.map (evalRingHom 0) = 0) (S : Set ℂ) (hS : S.Countable) (h0 : 0 ∉ S) :
    Dense {r : ℝ | ∀ δ ∈ S, ∀ z ∈ spectrum ℂ (P.map (evalRingHom (r : ℂ))),
      z + δ ∉ spectrum ℂ (P.map (evalRingHom (r : ℂ)))} := by
  let bad (δ : ℂ) := {r : ℂ | ∃ z ∈ spectrum ℂ (P.map (evalRingHom r)),
    z + δ ∈ spectrum ℂ (P.map (evalRingHom r))}
  have hc : (⋃ δ ∈ S, bad δ).Countable := hS.biUnion fun δ hδ =>
    (finite_spectral_resonances P hP (fun he => h0 (he ▸ hδ))).countable
  have hr := (hc.preimage Complex.ofReal_injective).dense_compl ℝ
  apply hr.mono
  intro r h δ hδ z hz hz'
  exact h (Set.mem_iUnion₂.mpr ⟨δ, hδ, z, hz, hz'⟩)

end Marcinkiewicz
