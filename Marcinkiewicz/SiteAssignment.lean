module

public import Marcinkiewicz.CollectiveComparison
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Fintype.CardEmbedding

/-! # Counting repeated tensor sites in ordered products

For a word of length k each of the n^k assignments of letters to sites
has the same weight. There are exactly n (n-1) ⋯ (n-k+1) injective
assignments. The remaining fraction is at most (k choose 2) / n.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff.SiteAssignment

open scoped Kronecker Matrix.Norms.L2Operator
open Finset

variable {n k : ℕ}

private theorem repeated_count (n k : ℕ) :
    n * (n^k - n.descFactorial k) ≤ k.choose 2 * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : n^(k+1) - n.descFactorial (k+1) ≤
        n * (n^k - n.descFactorial k) + k * n^k := by
      rw [Nat.descFactorial_succ, Nat.mul_sub, pow_succ']
      have h := Nat.mul_le_mul_right (n.descFactorial k) (show n ≤ n - k + k by omega)
      rw [add_mul] at h
      have := Nat.mul_le_mul_left k (n.descFactorial_le_pow k)
      omega
    refine (Nat.mul_le_mul_left n (step.trans (Nat.add_le_add_right ih _))).trans_eq ?_
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_succ]
    ring

/-- Two averages that agree on all assignments to distinct sites can differ
only on the repeated sites. Both summands have norm at most C. -/
theorem norm_average_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (f g : (Fin k → Fin n) → E) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a, ‖f a‖ ≤ C) (hg : ∀ a, ‖g a‖ ≤ C)
    (he : ∀ a, Function.Injective a → f a = g a) :
    ‖((n : ℝ)^k)⁻¹ • (∑ a, f a) - ((n : ℝ)^k)⁻¹ • (∑ a, g a)‖ ≤
      2 / (n : ℝ) * (k.choose 2 : ℝ) * C := by
  classical
  let bad := univ.filter (fun a : Fin k → Fin n => ¬Function.Injective a)
  let e : {a : Fin k → Fin n // Function.Injective a} ≃ (Fin k ↪ Fin n) :=
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a, a.injective⟩, fun _ => rfl, fun _ => rfl⟩
  have hc : bad.card = n^k - n.descFactorial k := by
    unfold bad
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl Function.Injective,
      Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have hcount : (n : ℝ) * bad.card ≤ (k.choose 2 : ℝ) * (n : ℝ)^k := by
    exact_mod_cast (show n * bad.card ≤ k.choose 2 * n^k by rw [hc]; exact repeated_count n k)
  have hsum : ∑ a ∈ bad, (f a - g a) = ∑ a, (f a - g a) :=
    sum_filter_of_ne fun a _ h ha => h (sub_eq_zero.mpr (he a ha))
  have hnorm : ‖∑ a ∈ bad, (f a - g a)‖ ≤ bad.card * (2 * C) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ bad, 2 * C := sum_le_sum fun a _ =>
        (norm_sub_le _ _).trans ((add_le_add (hf a) (hg a)).trans_eq (two_mul C).symm)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [← smul_sub, ← sum_sub_distrib, ← hsum, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hcount hC]

/-- At each site multiply just the letters assigned there, in their original order. -/
def localWord {M : Type*} [Monoid M] (a : Fin k → Fin n) (X : Fin k → M) (j : Fin n) : M :=
  (List.ofFn fun i => if j = a i then X i else 1).prod

private theorem localWord_unused {M : Type*} [Monoid M]
    (a : Fin k → Fin n) (X : Fin k → M) (j : Fin n) (h : ∀ i, j ≠ a i) :
    localWord a X j = 1 := by
  simp [localWord, h, List.ofFn_const]

/-- On distinct sites, the factor at a site is either one letter or the identity.
Thus a unital map need not be multiplicative to pass through each local product. -/
theorem localWord_map {M N : Type*} [Monoid M] [Monoid N] (f : M → N) (hf : f 1 = 1)
    (a : Fin k → Fin n) (ha : Function.Injective a) (X : Fin k → M) (j : Fin n) :
    f (localWord a X j) = localWord a (fun i => f (X i)) j := by
  induction k with
  | zero => simp [localWord, hf]
  | succ k ih =>
    let b := fun i : Fin k => a i.succ
    let Y := fun i : Fin k => X i.succ
    simp only [localWord, List.ofFn_succ, List.prod_cons]
    by_cases h : j = a 0
    · have h' (i : Fin k) : j ≠ b i := fun hi =>
        Fin.succ_ne_zero i (ha (hi.symm.trans h))
      simp only [ite_eq_left h]
      change f (X 0 * localWord b Y j) = f (X 0) * localWord b (fun i => f (Y i)) j
      rw [localWord_unused _ _ _ h', localWord_unused _ _ _ h', mul_one, mul_one]
    · simp only [ite_eq_right h, one_mul]
      exact ih b (ha.comp (Fin.succ_injective k)) Y

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Tensor product of a possibly different matrix at each site. -/
noncomputable def tensor : (m : ℕ) → (Fin m → Matrix d d ℂ) → Matrix (Sites d m) (Sites d m) ℂ
  | 0, _ => 1
  | m+1, X => tensor m (fun j => X j.succ) ⊗ₖ X 0

omit [Fintype d] in
theorem tensor_one (m : ℕ) : tensor m (fun _ => (1 : Matrix d d ℂ)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tensor, ih, Matrix.one_kronecker_one]; rfl

theorem tensor_mul (X Y : Fin n → Matrix d d ℂ) :
    tensor n (fun j => X j * Y j) = tensor n X * tensor n Y := by
  induction n with
  | zero => simp [tensor]
  | succ n ih =>
    simp only [tensor, ih, Matrix.mul_kronecker_mul]
    rfl

/-- Place a single matrix at the indicated site. -/
noncomputable def place (i : Fin n) (X : Matrix d d ℂ) :=
  tensor n (fun j => if j = i then X else 1)

private theorem place_zero (X : Matrix d d ℂ) :
    place (0 : Fin (n+1)) X = amplifyRight (Sites d n) d X := by
  simp [place, tensor, tensor_one]
  rfl

private theorem place_succ (i : Fin n) (X : Matrix d d ℂ) :
    place i.succ X = amplifyLeft (Sites d n) d (place i X) := by
  simp [place, tensor]
  rfl

theorem norm_place_le (i : Fin n) (X : Matrix d d ℂ) : ‖place i X‖ ≤ ‖X‖ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [place_zero]; exact NonUnitalStarAlgHom.norm_apply_le _ _
    | succ i =>
      rw [place_succ]
      exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (ih i)

theorem sum_place (X : Matrix d d ℂ) (m : ℕ) : ∑ i : Fin m, place i X = collectiveLie d m X := by
  induction m with
  | zero => simp [collectiveLie]
  | succ m ih =>
    rw [Fin.sum_univ_succ, add_comm (place (0 : Fin (m+1)) X), collectiveLie_succ, place_zero]
    refine congrArg (· + amplifyRight (Sites d m) d X) ?_
    change (∑ i : Fin m, (place i.succ X : Matrix (Sites d m × d) (Sites d m × d) ℂ)) = _
    rw [← ih, map_sum]
    exact sum_congr rfl fun i _ => place_succ i X

/-- Contribution of one assignment, before averaging. -/
noncomputable def term (a : Fin k → Fin n) (X : Fin k → Matrix d d ℂ) :=
  tensor n (localWord a X)

private theorem term_succ (a : Fin (k+1) → Fin n) (X : Fin (k+1) → Matrix d d ℂ) :
    term a X = place (a 0) (X 0) * term (fun i : Fin k => a i.succ) (fun i => X i.succ) := by
  unfold term place
  rw [← tensor_mul]
  apply congrArg (tensor n)
  funext j
  simp only [localWord, List.ofFn_succ, List.prod_cons]

private theorem term_zero (a : Fin 0 → Fin n) (X : Fin 0 → Matrix d d ℂ) : term a X = 1 := by
  unfold term
  rw [show localWord a X = fun _ => 1 by funext j; simp [localWord]]
  exact tensor_one _

theorem norm_term_le (a : Fin k → Fin n) (X : Fin k → Matrix d d ℂ) :
    ‖term a X‖ ≤ ∏ i, ‖X i‖ := by
  induction k with
  | zero =>
    have h := norm_collectiveMean_word_le ([] : List (Matrix d d ℂ)) n
    simpa [term_zero] using h
  | succ k ih =>
    rw [term_succ, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_place_le _ _) (ih _ _) (norm_nonneg _) (norm_nonneg _))

/-- The ordered product of k collective means is the average over the n^k assignments. -/
theorem expand (X : Fin k → Matrix d d ℂ) (n : ℕ) :
    (List.ofFn fun i => collectiveMean (X i) n).prod =
      ((n : ℝ)^k)⁻¹ • ∑ a : Fin k → Fin n, term a X := by
  induction k with
  | zero => simp [term_zero]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih,
      ← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp (fun a => term a X),
      Fintype.sum_prod_type]
    simp only [term_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, ← Finset.sum_mul, sum_place]
    rw [collectiveMean, smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_succ', mul_inv]

end Marcinkiewicz.FiniteCutoff.SiteAssignment
