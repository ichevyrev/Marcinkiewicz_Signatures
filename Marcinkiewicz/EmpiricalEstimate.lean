module

public import Marcinkiewicz.CutoffPolynomial
import Marcinkiewicz.SiteAssignment

/-! # The empirical compression estimate in the proof of Lemma 6

Equal contributions on distinct sites cancel. On repeated sites we bound
both products by the same power of a one-site bound.
-/

public section

namespace Marcinkiewicz.FiniteCutoff

open SiteAssignment
open scoped Matrix.Norms.L2Operator Kronecker

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] {n k : ℕ}

omit [Fintype d] in
private theorem compress_tensor (v : Matrix e d ℂ) (hv : v.conjTranspose * v = 1)
    (X : Fin n → Matrix e e ℂ) :
    (tensorEmbedding v n).conjTranspose * tensor n X * tensorEmbedding v n =
      tensor n (fun i => v.conjTranspose * X i * v) := by
  induction n with
  | zero => rw [tensor, tensor, Matrix.mul_one, tensorEmbedding_isometry _ hv]
  | succ n ih =>
    have h := compress_kronecker (tensorEmbedding v n) v (tensor n (fun j => X j.succ)) (X 0)
    rw [ih] at h
    exact h

private theorem compress_distinct (v : Matrix e d ℂ) (hv : v.conjTranspose * v = 1)
    (B : Fin k → Matrix e e ℂ) (A : Fin k → Matrix d d ℂ)
    (hA : ∀ i, v.conjTranspose * B i * v = A i)
    (a : Fin k → Fin n) (ha : Function.Injective a) :
    (tensorEmbedding v n).conjTranspose * term a B * tensorEmbedding v n = term a A := by
  rw [term, term, compress_tensor v hv]
  apply congrArg (tensor n)
  funext j
  have h := localWord_map (fun Z => v.conjTranspose * Z * v) (by rw [Matrix.mul_one, hv]) a ha B j
  simpa only [hA] using h

private theorem norm_compression_le (V : Matrix e d ℂ) (hV : V.conjTranspose * V = 1)
    (Z : Matrix e e ℂ) : ‖V.conjTranspose * Z * V‖ ≤ ‖Z‖ := by
  have hv : ‖V‖ ≤ 1 := by
    have H := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [hV] at H
    have h1 : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix d d ℂ)
      rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
      nlinarith
    nlinarith
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h := Matrix.l2_opNorm_mul V.conjTranspose Z
  rw [Matrix.l2_opNorm_conjTranspose] at h
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
    (h.trans (mul_le_of_le_one_left (norm_nonneg _) hv))

private theorem norm_term_le_pow (X : Fin k → Matrix d d ℂ) {L : ℝ}
    (hx : ∀ i, ‖X i‖ ≤ L) (a : Fin k → Fin n) : ‖term a X‖ ≤ L^k := by
  apply (norm_term_le _ _).trans
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg (X i)) (fun i _ => hx i)

omit [Fintype d] [DecidableEq d] [DecidableEq e] in
private theorem compress_sum {α : Type*} [Fintype α] (V : Matrix e d ℂ)
    (t : ℝ) (Z : α → Matrix e e ℂ) :
    V.conjTranspose * (t • ∑ i, Z i) * V = t • ∑ i, V.conjTranspose * Z i * V := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

private theorem norm_word_compression_le (v : Matrix e d ℂ) (hv : v.conjTranspose * v = 1)
    (B : Fin k → Matrix e e ℂ) (A : Fin k → Matrix d d ℂ)
    (hA : ∀ i, v.conjTranspose * B i * v = A i)
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ i, ‖B i‖ ≤ L) (hn : 0 < n) :
    ‖(tensorEmbedding v n).conjTranspose * (List.ofFn fun i => collectiveMean (B i) n).prod *
      tensorEmbedding v n - (List.ofFn fun i => collectiveMean (A i) n).prod‖ ≤
      2 / (n : ℝ) * (k.choose 2 : ℝ) * L^k := by
  have ha (i : Fin k) : ‖A i‖ ≤ L := by
    rw [← hA]
    exact (norm_compression_le v hv _).trans (hb i)
  let V := tensorEmbedding v n
  rw [expand B, expand A, compress_sum]
  exact norm_average_sub_le hn (fun a => V.conjTranspose * term a B * V) (fun a => term a A)
    (pow_nonneg hL k)
    (fun a => (norm_compression_le V (tensorEmbedding_isometry v hv n) _).trans (norm_term_le_pow B hb a))
    (norm_term_le_pow A ha) (compress_distinct v hv B A hA)

variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι]

/-- The ordered product estimate before averaging over the orders of the letters.
Any common bound on the absolute readouts works, in particular the paper's L*. -/
theorem Measurement.norm_word_sub_empirical_le (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    {L : ℝ} (hL : 0 ≤ L) (hz : ∀ u i, |z u i| ≤ L) (w : List ι) (hn : 0 < n) :
    ‖(w.map (fun i => collectiveMean (H i) n)).prod -
      (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod)‖ ≤
      2 / (n : ℝ) * (w.length.choose 2 : ℝ) * L^w.length := by
  let B (i : ι) := realDiagonal (fun p : o × d => z p.1 i)
  have hc (i : ι) : E.dilation.conjTranspose * B i * E.dilation = H i :=
    (E.compress_diagonal (fun u => z u i)).trans (hH i)
  have hb (i : ι) : ‖B i‖ ≤ L := by
    dsimp only [B, realDiagonal]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro p
    simpa using hz p.1 i
  have h := norm_word_compression_le E.dilation E.dilation_isometry (B ∘ w.get)
    (H ∘ w.get) (fun i => hc _) hL (fun i => hb _) hn
  rw [norm_sub_rev, ← E.compress_empirical_word z w n]
  conv_lhs =>
    rw [← List.ofFn_get w]
    simp only [List.map_ofFn, Function.comp_def]
  exact h

/-- Lemma 6, monomial estimate. The error is at most twice the fraction
of repeated-site assignments times L to the power of the word length. -/
theorem Measurement.norm_symmetrisedWord_sub_empirical_le (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    {L : ℝ} (hL : 0 ≤ L) (hz : ∀ u i, |z u i| ≤ L) (w : List ι) (hn : 0 < n) :
    ‖symmetrisedMatrixProduct (fun i => collectiveMean (H i) n) w -
      (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod)‖ ≤
      2 / (n : ℝ) * (w.length.choose 2 : ℝ) * L^w.length := by
  let M := (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod)
  let D (v : List ι) := (v.map (fun i => collectiveMean (H i) n)).prod
  let c := 2 / (n : ℝ) * (w.length.choose 2 : ℝ) * L^w.length
  have h (v : List ι) (hv : v ∈ w.permutations) : ‖D v - M‖ ≤ c := by
    have hp := List.perm_of_mem_permutations hv
    simpa only [D, M, c, hp.length_eq, (hp.map _).prod_eq] using
      E.norm_word_sub_empirical_le z H hH hL hz v hn
  have hs := norm_list_sum_sub_sum_le (D := D) (P := fun _ => M) w.permutations h
  rw [List.length_permutations] at hs
  have he : (w.length.factorial : ℝ)⁻¹ • (w.permutations.map (fun _ => M)).sum = M := by
    rw [List.map_const', List.sum_replicate, List.length_permutations,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  change ‖(w.length.factorial : ℝ)⁻¹ • (w.permutations.map D).sum - M‖ ≤ c
  rw [← he, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (inv_mul_cancel_left₀ (by positivity) c)

/-- Equation (empirical compression) from Lemma 6 with a constant uniform
over all positive tensor sizes, including the case of constant polynomials. -/
theorem Measurement.exists_symmetrisedPolynomial_sub_empirical_bound (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖symmetrisedMatrixPolynomial (fun i => collectiveMean (H i) n) p -
        (E.product n).integrate (fun a => MvPolynomial.eval (empiricalMean z n a) p)‖ ≤ C / n := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨R, hR⟩ := (Set.finite_range (fun ui : o × ι => |z ui.1 ui.2|)).bddAbove
    let L := max 0 R
    have hL : 0 ≤ L := le_max_left _ _
    have hz (u i) : |z u i| ≤ L := (hR (Set.mem_range_self (u, i))).trans (le_max_right _ _)
    let w := m.toMultiset.toList
    refine ⟨‖c‖ * (2 * (w.length.choose 2 : ℝ) * L^w.length), by positivity, ?_⟩
    intro n hn
    simp only [symmetrisedMatrixPolynomial_monomial, eval_monomial_multiset, Measurement.integrate_mul,
      ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left (E.norm_symmetrisedWord_sub_empirical_le z H hH hL hz w hn)
      (norm_nonneg c)).trans_eq (by ring)
  | add p q hp hq =>
    obtain ⟨C, hC, hc⟩ := hp
    obtain ⟨D, hD, hd⟩ := hq
    refine ⟨C + D, add_nonneg hC hD, fun n hn => ?_⟩
    simp only [map_add, Measurement.integrate_add, add_sub_add_comm, add_div]
    exact (norm_add_le _ _).trans (add_le_add (hc n hn) (hd n hn))

end Marcinkiewicz.FiniteCutoff
