module

public import Marcinkiewicz.ProductStateMoments
import Marcinkiewicz.SiteAssignment
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-! # The uniform product-state estimate in the proof of Lemma 7 -/

public section

namespace Marcinkiewicz.FiniteCutoff

open SiteAssignment
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {k n : ℕ}

private theorem productState_tensor (T : densityMatrices d) (X : Fin n → Matrix d d ℂ) :
    productState T n (tensor n X) = ∏ j, (X j * T.val).trace := by
  induction n with
  | zero => simp [tensor, productState_one]
  | succ n ih =>
    rw [tensor, productState_kronecker, ih, Fin.prod_univ_succ, mul_comm]

private theorem productState_distinct (T : densityMatrices d)
    (X : Fin k → Matrix d d ℂ) (a : Fin k → Fin n) (ha : Function.Injective a) :
    productState T n (term a X) = ∏ i, (X i * T.val).trace := by
  let f (Z : Matrix d d ℂ) := (Z * T.val).trace
  have hf : f 1 = 1 := by simp [f, trace_eq_one_of_mem_densityMatrices d T.property]
  rw [term, productState_tensor]
  change (∏ j, f (localWord a X j)) = ∏ i, f (X i)
  simp_rw [localWord_map f hf a ha, localWord, List.prod_ofFn]
  rw [Finset.prod_comm]
  simp

private theorem norm_productState_le (T : densityMatrices d) (n : ℕ)
    (Z : Matrix (Sites d n) (Sites d n) ℂ) : ‖productState T n Z‖ ≤ ‖Z‖ := by
  have h := PositiveLinearMap.norm_map_star_mul_le (productState T n) 1 Z
  simp only [star_one, one_mul, productState_one, norm_one, Real.sqrt_one] at h
  have hh := (productState T n).norm_apply_le_of_nonneg _ (star_mul_self_nonneg Z)
  rw [productState_one, norm_one, one_mul, CStarRing.norm_star_mul_self] at hh
  exact h.trans ((Real.sqrt_le_sqrt hh).trans_eq (by rw [← sq, Real.sqrt_sq (norm_nonneg _)]))

/-- The ordered-word estimate in Lemma 7, for any one-site density T.
The error bound is independent of T and the matrices need not commute. -/
theorem norm_productState_word_sub_le (T : densityMatrices d) (X : Fin k → Matrix d d ℂ)
    (hn : 0 < n) :
    ‖productState T n (List.ofFn fun i => collectiveMean (X i) n).prod -
      ∏ i, (X i * T.val).trace‖ ≤ 2 / (n : ℝ) * (k.choose 2 : ℝ) * ∏ i, ‖X i‖ := by
  let f (a : Fin k → Fin n) := productState T n (term a X)
  let c := ∏ i, (X i * T.val).trace
  have hX (i) : ‖(X i * T.val).trace‖ ≤ ‖X i‖ := by
    have h := norm_productState_le T 1 (collectiveMean (X i) 1)
    have he : productState T 1 (collectiveMean (X i) 1) = (X i * T.val).trace := by
      simp [collectiveMean, productState_collective]
    rw [he] at h
    exact h.trans (norm_collectiveMean_le _ _)
  have hc : ‖c‖ ≤ ∏ i, ‖X i‖ := by
    rw [show c = ∏ i, (X i * T.val).trace from rfl, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hX i)
  have h := norm_average_sub_le hn f (fun _ => c) (by positivity : 0 ≤ ∏ i, ‖X i‖)
    (fun a => (norm_productState_le T n _).trans (norm_term_le a X))
    (fun _ => hc) (productState_distinct T X)
  have hconst : ((n : ℝ)^k)⁻¹ • (∑ _a : Fin k → Fin n, c) = c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hconst] at h
  rw [expand, ← Complex.coe_smul, map_smul, map_sum, Complex.coe_smul]
  exact h

end Marcinkiewicz.FiniteCutoff
