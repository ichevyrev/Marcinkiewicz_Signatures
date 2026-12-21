module

public import Marcinkiewicz.CollectiveComparison
public import Marcinkiewicz.CutoffDilation
public import Marcinkiewicz.TraceDualBounds

/-! # Measured empirical monomials and collective matrix words -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker Topology

variable {o d ι : Type*} [Fintype o] [DecidableEq o] [Fintype d] [DecidableEq d]

/-- Diagonal matrix of a real outcome statistic. -/
noncomputable def realDiagonal {e : Type*} [DecidableEq e] (y : e → ℝ) : Matrix e e ℂ :=
  Matrix.diagonal fun u => (y u : ℂ)

private theorem add_diagonal_kronecker {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (x : a → ℝ) (y : b → ℝ) :
    realDiagonal x ⊗ₖ 1 + 1 ⊗ₖ realDiagonal y = realDiagonal (fun p : a×b => x p.1 + y p.2) := by
  have hx := Matrix.diagonal_kronecker_diagonal (fun a => (x a : ℂ)) (fun _ : b => (1:ℂ))
  have hy := Matrix.diagonal_kronecker_diagonal (fun _ : a => (1:ℂ)) (fun b => (y b : ℂ))
  simp only [Matrix.diagonal_one, mul_one] at hx
  simp only [Matrix.diagonal_one, one_mul] at hy
  rw [realDiagonal, realDiagonal, hx, hy, Matrix.diagonal_add]
  simp [realDiagonal]

theorem collectiveLie_realDiagonal (y : o → ℝ) (n : ℕ) :
    collectiveLie o n (realDiagonal y) = realDiagonal (outcomeSum y n) := by
  induction n with
  | zero => change 0 = Matrix.diagonal (fun _ : PUnit => ((0 : ℝ) : ℂ)); simp
  | succ n ih =>
    rw [collectiveLie_succ, ih]
    exact add_diagonal_kronecker (outcomeSum y n) y

private theorem scale_realDiagonal {e : Type*} [DecidableEq e] (r : ℝ) (y : e → ℝ) :
    r • realDiagonal y = realDiagonal (fun u => r*y u) := by
  rw [realDiagonal, ← Matrix.diagonal_smul, realDiagonal]
  simp only [Pi.smul_def, Complex.real_smul, Complex.ofReal_mul]

theorem collectiveMean_realDiagonal (y : o → ℝ) (n : ℕ) :
    collectiveMean (realDiagonal y) n = realDiagonal (fun a => (n:ℝ)⁻¹ * outcomeSum y n a) := by
  rw [collectiveMean, collectiveLie_realDiagonal, scale_realDiagonal]

omit [Fintype o] [DecidableEq o] in
private theorem outcomeSum_comp {e : Type*} (r : e → o) (y : o → ℝ) (n : ℕ) (a : Sites e n) :
    outcomeSum (fun u => y (r u)) n a = outcomeSum y n (siteMap r n a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [outcomeSum, siteMap, ih]

omit [Fintype o] [DecidableEq o] in
private theorem empiricalMean_apply [Fintype ι] (z : o → ι → ℝ) (n : ℕ) (a : Sites o n) (i : ι) :
    empiricalMean z n a i = (n:ℝ)⁻¹ * outcomeSum (fun u => z u i) n a := by
  have hh (m : ℕ) (v : Sites o m) : observationSum z m v i = outcomeSum (fun u => z u i) m v := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [outcomeSum, observationSum, Pi.add_apply, ih]
  change (n:ℝ)⁻¹ * observationSum z n a i = _
  rw [hh]

private theorem realDiagonal_word {e : Type*} [Fintype e] [DecidableEq e] (f : ι → e → ℝ) (w : List ι) :
    (w.map (fun i => realDiagonal (f i))).prod = realDiagonal (fun x => (w.map (fun i => f i x)).prod) := by
  induction w with
  | nil => simp [realDiagonal]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [realDiagonal, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

/-- The diagonal word in the dilation compresses to its empirical monomial. -/
theorem Measurement.compress_empirical_word [Fintype ι] (E : Measurement o d)
    (z : o → ι → ℝ) (w : List ι) (n : ℕ) :
    let V := tensorEmbedding E.dilation n
    let B := fun i => realDiagonal (fun p : o × d => z p.1 i)
    V.conjTranspose * (w.map (fun i => collectiveMean (B i) n)).prod * V =
      (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod) := by
  intro V B
  have hb (i : ι) : collectiveMean (B i) n =
      realDiagonal (fun p => empiricalMean z n (siteMap (Prod.fst : o × d → o) n p) i) := by
    dsimp only [B]
    rw [collectiveMean_realDiagonal]
    simp only [empiricalMean_apply, ← outcomeSum_comp]
  simp only [hb]
  rw [realDiagonal_word]
  exact E.product_compress_diagonal n (fun a => (w.map (empiricalMean z n a)).prod)

/-- Any fixed ordered word of collective means is asymptotic in operator norm to
the measurement of its commutative monomial on empirical coordinates. -/
theorem Measurement.tendsto_word_sub_empirical [Fintype ι] (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    (w : List ι) :
    Tendsto (fun n => ‖(w.map (fun i => collectiveMean (H i) n)).prod -
      (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod)‖) atTop (𝓝 0) := by
  let B (i : ι) := realDiagonal (fun p : o × d => z p.1 i)
  have hc (i : ι) : E.dilation.conjTranspose * B i * E.dilation = H i :=
    (E.compress_diagonal (fun u => z u i)).trans (hH i)
  have h := tendsto_collectiveMean_word_compression E.dilation E.dilation_isometry B H hc w
  refine h.congr (fun n => ?_)
  rw [norm_sub_rev]
  congr 2
  exact E.compress_empirical_word z w n

private theorem tendsto_sum_diff {α : Type*} {A : ℕ → Type*} [∀ n, NormedAddCommGroup (A n)]
    (w : List α) (f g : (n : ℕ) → α → A n)
    (h : ∀ i ∈ w, Tendsto (fun n => ‖f n i - g n i‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(w.map (f n)).sum - (w.map (g n)).sum‖) atTop (𝓝 0) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hlim := (h a List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [add_zero] at hlim
    apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
    intro n
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm]
    exact norm_add_le _ _

/-- Symmetric substitution of a monomial has the same empirical approximation. -/
theorem Measurement.tendsto_symmetrisedWord_sub_empirical [Fintype ι] (E : Measurement o d)
    (z : o → ι → ℝ) (H : ι → Matrix d d ℂ) (hH : ∀ i, E.integrate (fun u => z u i) = H i)
    (w : List ι) :
    Tendsto (fun n => ‖symmetrisedMatrixProduct (fun i => collectiveMean (H i) n) w -
      (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod)‖) atTop (𝓝 0) := by
  let f (n : ℕ) (v : List ι) := (v.map (fun i => collectiveMean (H i) n)).prod
  let g (n : ℕ) := (E.product n).integrate (fun a => (w.map (empiricalMean z n a)).prod)
  have hw (v : List ι) (hv : v ∈ w.permutations) :
      Tendsto (fun n => ‖f n v - g n‖) atTop (𝓝 0) := by
    have H' := E.tendsto_word_sub_empirical z H hH v
    simpa only [f, g, ((List.perm_of_mem_permutations hv).map _).prod_eq] using H'
  have H' := (tendsto_sum_diff w.permutations f (fun n _ => g n) hw).const_mul ‖(w.length.factorial : ℝ)⁻¹‖
  rw [mul_zero] at H'
  refine H'.congr (fun n => ?_)
  change ‖(w.length.factorial : ℝ)⁻¹‖ * _ = ‖_ - g n‖
  rw [← norm_smul, smul_sub]
  congr 2
  simp only [List.map_const', List.sum_replicate, List.length_permutations]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Nat.factorial_ne_zero _

end Marcinkiewicz.FiniteCutoff
