module

public import Marcinkiewicz.SpectralContinuity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Spectral endpoints under nonnormal perturbations in varying dimensions -/

public section

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace Marcinkiewicz

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Normalized complex trace, with algebraic multiplicity in its spectral formula. -/
@[expose] noncomputable def normalizedTrace (A : Matrix d d ℂ) : ℂ := A.trace / Fintype.card d

/-- A disk containing the spectrum bounds the normalized trace, independently
of the matrix dimension. -/
theorem norm_normalizedTrace_le_of_spectrum (A : Matrix d d ℂ) {R : ℝ}
    (hR : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ R) : ‖normalizedTrace A‖ ≤ R := by
  have hc : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  rw [normalizedTrace, norm_div, Complex.norm_natCast, div_le_iff₀ hc,
    A.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  have h := Multiset.sum_le_card_nsmul (A.charpoly.roots.map (‖·‖)) R (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact hR z (A.mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz)))
  simpa only [Multiset.card_map, ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, nsmul_eq_mul, mul_comm] using h

theorem norm_normalizedTrace_le (A : Matrix d d ℂ) : ‖normalizedTrace A‖ ≤ ‖A‖ :=
  norm_normalizedTrace_le_of_spectrum A fun _ hz => spectrum.norm_le_norm_of_mem hz

omit [Nonempty d] in
/-- For a spectral value of αQ + E, its numerical value differs by at most
the operator norm of E from α times a real Rayleigh quotient of Q. -/
theorem exists_rayleigh_of_mem_spectrum {Q E : Matrix d d ℂ} (hQ : Q.IsHermitian) (α : ℂ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (α • Q + E)) :
    ∃ t : ℝ, |t| ≤ ‖Q‖ ∧ ‖z - α * t‖ ≤ ‖E‖ ∧
      ∀ a b : ℝ, a • Q ≤ b • (1 : Matrix d d ℂ) → a * t ≤ b := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := d)
  have hz' : z ∈ spectrum ℂ (L (α • Q + E)).toLinearMap := by
    rw [← ContinuousLinearMap.spectrum_eq]
    exact (AlgEquiv.spectrum_eq L _).symm ▸ hz
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz').exists_hasEigenvector
  let x := (‖v‖ : ℂ)⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, hv.2]
  have hev : L (α • Q + E) x = z • x := by
    dsimp [x]
    rw [map_smul, show L (α • Q + E) v = z • v from hv.apply_eq_smul, smul_comm]
  let q := inner ℂ x (L Q x)
  have hreal : (q.re : ℂ) = q := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).coe_re_inner_self_apply x
  have hbound (A : Matrix d d ℂ) : ‖inner ℂ x (L A x)‖ ≤ ‖A‖ := by
    apply (norm_inner_le_norm _ _).trans
    simpa [hx, L, Matrix.l2_opNorm_toEuclideanCLM] using (L A).le_opNorm x
  have hxx : inner ℂ x x = 1 := by simp [inner_self_eq_norm_sq_to_K, hx]
  have he : α * q + inner ℂ x (L E x) = z := by
    have := congrArg (inner ℂ x) hev
    simpa [q, map_add, map_smul, inner_add_right, inner_smul_right, hx] using this
  refine ⟨q.re, ?_, ?_, ?_⟩
  · exact (Complex.abs_re_le_norm q).trans (hbound Q)
  · rw [hreal, ← he, add_sub_cancel_left]
    exact hbound E
  · intro a b hab
    have hpos := (Matrix.le_iff.mp hab).dotProduct_mulVec_nonneg (WithLp.ofLp x)
    rw [dotProduct_comm, ← Matrix.ofLp_toEuclideanCLM, ← EuclideanSpace.inner_eq_star_dotProduct] at hpos
    change 0 ≤ inner ℂ x (L (b • 1 - a • Q) x) at hpos
    simp only [← Complex.coe_smul, map_sub, map_smul, map_one, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_right,
      inner_smul_right, hxx, mul_one, sub_nonneg] at hpos
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, q] using (Complex.le_def.mp hpos).1

/-- A positive amount of mass above b forces a moment to exceed aᵏ for a < b. -/
theorem exists_lt_integral_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hm : 0 < μ.real {x | b ≤ f x}) :
    ∃ k : ℕ, a ^ k < ∫ x, f x ^ k ∂μ := by
  let S := {x | b ≤ f x}
  have hb := ha.trans_lt hab
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).mpr hab)
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hm).exists
  have hpow : a ^ k < μ.real S * b ^ k := by
    exact (div_lt_iff₀ (pow_pos hb k)).mp (by simpa [div_pow] using hk)
  refine ⟨k, hpow.trans_le ?_⟩
  apply le_trans _ (setIntegral_le_integral (s := S) (hi k) (hn.mono fun x hx => pow_nonneg hx k))
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _).integrableOn (hi k).integrableOn
    (measurableSet_le measurable_const hf) (fun x hx => pow_le_pow_left₀ hb.le hx k)

/-- High powers detect points near the upper support endpoint from arbitrary
positive normalized combinations of traces on invariant blocks. -/
theorem eventually_exists_norm_gt_of_trace_moments
    {I : ℕ → Type*} [∀ n, Fintype (I n)] {D : (n : ℕ) → I n → Type*}
    [∀ n i, Fintype (D n i)] [∀ n i, DecidableEq (D n i)] [∀ n i, Nonempty (D n i)]
    (M : ∀ n i, Matrix (D n i) (D n i) ℂ) (w : ∀ n, I n → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (htotal : ∀ n, ∑ i, w n i = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ)
    (hmom : ∀ k : ℕ, Tendsto (fun n => ∑ i, w n i • normalizedTrace ((M n i)^k))
      atTop (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hm : 0 < μ.real {x | b ≤ f x}) :
    ∀ᶠ n in atTop, ∃ i, ∃ z ∈ spectrum ℂ (M n i), a < ‖z‖ := by
  obtain ⟨k, hk⟩ := exists_lt_integral_pow hf hn hi ha hab hm
  have hh : a ^ k < ‖((∫ x, f x ^ k ∂μ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hk.trans_le (le_abs_self _)
  filter_upwards [((hmom k).norm.eventually_const_lt hh)] with n hlarge
  by_contra! h
  have hbound (i : I n) : ‖normalizedTrace ((M n i)^k)‖ ≤ a^k := by
    apply norm_normalizedTrace_le_of_spectrum
    rw [spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _) k]
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_pow z k).le.trans (pow_le_pow_left₀ (norm_nonneg z) (h i z hz) k)
  apply hlarge.not_ge
  calc
    _ ≤ ∑ i, ‖w n i • normalizedTrace ((M n i)^k)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w n i * a ^ k := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (hw n i)]
      exact mul_le_mul_of_nonneg_left (hbound i) (hw n i)
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

private noncomputable def normalizedTraceLinear (d : Type*) [Fintype d] :
    Matrix d d ℂ →ₗ[ℝ] ℂ where
  toFun := normalizedTrace
  map_add' x y := by simp [normalizedTrace, add_div]
  map_smul' a x := by simp [normalizedTrace, Complex.real_smul, mul_div_assoc]

omit [DecidableEq d] [Nonempty d] in
private theorem normalizedTraceLinear_apply (X : Matrix d d ℂ) :
    normalizedTraceLinear d X = normalizedTrace X := rfl

/-- Convergence of power moments under real-linear functionals implies
convergence against each real polynomial test in varying matrix dimensions. -/
theorem tendsto_linearMap_polynomial {D : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (Q : ∀ n, Matrix (D n) (D n) ℂ)
    (L : ∀ n, Matrix (D n) (D n) ℂ →ₗ[ℝ] ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hi : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ)
    (hm : ∀ k : ℕ, Tendsto (fun n => L n ((Q n)^k)) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ))) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval (f x)) μ ∧
    Tendsto (fun n => L n (Polynomial.aeval (Q n) p)) atTop
      (𝓝 ((∫ x, p.eval (f x) ∂μ : ℝ) : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [integral_add hp.1 hq.1, Complex.ofReal_add]
    exact hp.2.add hq.2
  | monomial k a =>
    simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    refine ⟨(hi k).const_mul a, ?_⟩
    rw [integral_const_mul, Complex.ofReal_mul]
    simpa only [map_smul, Complex.real_smul]
      using (hm k).const_mul (a : ℂ)

/-- Convergence of actual power traces implies convergence against each real
polynomial test. The dimension may vary with n. -/
theorem tendsto_normalizedTrace_polynomial {D : ℕ → Type*}
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (Q : ∀ n, Matrix (D n) (D n) ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hi : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ)
    (hm : ∀ k : ℕ, Tendsto (fun n => normalizedTrace ((Q n)^k)) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ))) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval (f x)) μ ∧
    Tendsto (fun n => normalizedTrace (Polynomial.aeval (Q n) p)) atTop
      (𝓝 ((∫ x, p.eval (f x) ∂μ : ℝ) : ℂ)) :=
  tendsto_linearMap_polynomial Q (fun n => normalizedTraceLinear (D n)) hi hm p

/-- Dimension-independent control of the error in a fixed power. -/
theorem norm_pow_sub_pow_le_of_bound {A : Type*} [NormedRing A] [NormOneClass A]
    (x y : A) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (k : ℕ) :
    ‖x^k - y^k‖ ≤ (r+1)^k * ‖x-y‖ := by
  have hr := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : x^(k+1) - y^(k+1) = (x^k-y^k)*x + y^k*(x-y) := by
      simp only [pow_succ, sub_mul, mul_sub]; abel
    rw [hsplit]
    calc
      _ ≤ ‖x^k-y^k‖ * ‖x‖ + ‖y^k‖ * ‖x-y‖ := (norm_add_le ..).trans
        (add_le_add (norm_mul_le ..) (norm_mul_le ..))
      _ ≤ ((r+1)^k * ‖x-y‖) * r + (r+1)^k * ‖x-y‖ := by
        gcongr
        exact (norm_pow_le y k).trans (pow_le_pow_left₀ (norm_nonneg y) (by linarith) k)
      _ = _ := by rw [pow_succ]; ring

/-- Contractive real-linear functionals of each fixed power detect an
operator-norm small perturbation uniformly in dimension. -/
theorem tendsto_linearMap_pow_sub {D : ℕ → Type*} [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    (L : ∀ n, Matrix (D n) (D n) ℂ →ₗ[ℝ] ℂ) (hL : ∀ n X, ‖L n X‖ ≤ ‖X‖)
    (A B : ∀ n, Matrix (D n) (D n) ℂ) {R : ℝ} (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ R)
    (hd : Tendsto (fun n => ‖A n - B n‖) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => L n ((A n)^k) - L n ((B n)^k)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n => (R+1+1)^k * ‖A n - B n‖) (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [hB, hd.eventually_lt_const zero_lt_one] with n hn hdn
    have ha : ‖A n‖ ≤ R+1 := by linarith [norm_le_norm_add_norm_sub' (A n) (B n)]
    have hb : ‖B n‖ ≤ R+1 := by linarith
    rw [← map_sub]
    exact (hL n _).trans (norm_pow_sub_pow_le_of_bound _ _ ha hb k)
  · simpa only [mul_zero] using hd.const_mul ((R+1+1)^k)

/-- Operator-norm small perturbations preserve each normalized trace moment
of a bounded family, uniformly in dimension. -/
theorem tendsto_normalizedTrace_pow_sub {D : ℕ → Type*} [∀ n, Fintype (D n)]
    [∀ n, DecidableEq (D n)] [∀ n, Nonempty (D n)]
    (A B : ∀ n, Matrix (D n) (D n) ℂ) {R : ℝ} (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ R)
    (hd : Tendsto (fun n => ‖A n - B n‖) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => normalizedTrace ((A n)^k) - normalizedTrace ((B n)^k)) atTop (𝓝 0) :=
  tendsto_linearMap_pow_sub (fun n => normalizedTraceLinear (D n))
    (fun _ X => norm_normalizedTrace_le X) A B hB hd k

section Varying

variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
  [∀ n, Nonempty (D n)]
  (Q E : ∀ n, Matrix (D n) (D n) ℂ)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Affine shifts of a small perturbation preserve moments tested by any
family of contractive real-linear functionals. -/
theorem affine_linearMap_moments
    (L : ∀ n, Matrix (D n) (D n) ℂ →ₗ[ℝ] ℂ) (hL : ∀ n X, ‖L n X‖ ≤ ‖X‖) (α β : ℂ) (a s : ℝ) (hβα : β*α = (a : ℂ))
    {R : ℝ} (hQ : ∀ᶠ n in atTop, ‖Q n‖ ≤ R)
    (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hi : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ)
    (hm : ∀ k : ℕ, Tendsto (fun n => L n ((Q n)^k)) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ))) (k : ℕ) :
    Integrable (fun x => (s + a * f x)^k) μ ∧
    Tendsto (fun n => L n
      (((s : ℂ) • 1 + β • (α • Q n + E n))^k)) atTop
        (𝓝 ((∫ x, (s + a * f x)^k ∂μ : ℝ) : ℂ)) := by
  let A (n : ℕ) := (s : ℂ) • (1 : Matrix (D n) (D n) ℂ) + β • (α • Q n + E n)
  let B (n : ℕ) := s • (1 : Matrix (D n) (D n) ℂ) + a • Q n
  let p : Polynomial ℝ := (Polynomial.C s + Polynomial.C a * Polynomial.X)^k
  obtain ⟨hint, hbase⟩ := tendsto_linearMap_polynomial Q L hi hm p
  simp only [p, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X] at hint hbase
  refine ⟨hint, ?_⟩
  have hb : Tendsto (fun n => L n ((B n)^k)) atTop (𝓝 ((∫ x, (s+a*f x)^k ∂μ : ℝ) : ℂ)) := by
    simpa only [B, p, map_pow, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hbase
  have hdiff (n : ℕ) : A n - B n = β • E n := by
    dsimp [A, B]
    rw [smul_add, smul_smul, hβα, Complex.coe_smul]
    abel
  have hbnd : ∀ᶠ n in atTop, ‖B n‖ ≤ |s| + |a| * R := by
    filter_upwards [hQ] with n hn
    apply (norm_add_le ..).trans
    simp only [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hn (abs_nonneg a)) _
  have ht := tendsto_linearMap_pow_sub L hL A B hbnd (by
    simpa only [hdiff, norm_smul, mul_zero] using hE.const_mul ‖β‖) k
  simpa only [sub_add_cancel, zero_add] using ht.add hb

private theorem affine_spectrum (s : ℝ) (β : ℂ) (B : Matrix d d ℂ) :
    spectrum ℂ ((s : ℂ) • 1 + β • B) = (fun z : ℂ => s + β*z) '' spectrum ℂ B := by
  have h := spectrum.map_polynomial_aeval_of_nonempty B
    (Polynomial.C (s : ℂ) + Polynomial.C β * Polynomial.X)
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ B)
  simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] using h

omit [IsProbabilityMeasure μ] in
/-- A spectral-norm test for affine shifts gives a lower bound for the real
spectral endpoint when a family lies close to a real line. -/
theorem eventually_exists_re_gt_of_affine_norm_detection
    (α : ℂ) (hα : α ≠ 0) (hherm : ∀ n, (Q n).IsHermitian)
    {R : ℝ} (hR : 0 ≤ R) (hQ : ∀ᶠ n in atTop, ‖Q n‖ ≤ R)
    (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hfR : ∀ᵐ x ∂μ, |f x| ≤ R)
    (hdetect : ∀ s a b : ℝ, (∀ᵐ x ∂μ, 0 ≤ s + α.re * f x) → 0 ≤ a → a < b →
      0 < μ.real {x | b ≤ s + α.re * f x} →
      ∀ᶠ n in atTop, ∃ z ∈ spectrum ℂ
        ((s : ℂ) • 1 + ((α.re : ℂ)/α) • (α • Q n + E n)), a < ‖z‖)
    {l b : ℝ} (hlb : l < b) (hmass : 0 < μ.real {x | b ≤ α.re * f x}) :
    ∀ᶠ n in atTop, ∃ z ∈ spectrum ℂ (α • Q n + E n), l < z.re := by
  let β := (α.re : ℂ) / α
  have hβα : β * α = (α.re : ℂ) := div_mul_cancel₀ _ hα
  let s := |l| + |α.re| * R + 1
  have hs : ∀ t : ℝ, |t| ≤ R → 0 ≤ s + α.re * t := by
    intro t ht
    have := neg_abs_le (α.re*t)
    rw [abs_mul] at this
    dsimp [s]
    linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg α.re), abs_nonneg l]
  let u := (l+b)/2
  have hlu : l < u := by dsimp [u]; linarith
  have hub : u < b := by dsimp [u]; linarith
  have hsu : 0 ≤ s+u := by dsimp [s]; linarith [neg_abs_le l, mul_nonneg (abs_nonneg α.re) hR]
  have ht := hdetect s (s+u) (s+b) (hfR.mono fun x hx => hs _ hx)
    hsu (by linarith) (by simpa using hmass)
  have herr := (hE.const_mul (1+‖β‖)).eventually_lt_const
    (show (1+‖β‖)*0 < u-l by linarith)
  filter_upwards [ht, herr, hQ] with n hn he hnQ
  obtain ⟨y, hy, hlarge⟩ := hn
  obtain ⟨z, hz, rfl⟩ := affine_spectrum s β (α • Q n + E n) ▸ hy
  obtain ⟨t, htR, hzt, -⟩ := exists_rayleigh_of_mem_spectrum (hherm n) α hz
  have heq : (s : ℂ) + β*z = (↑(s+α.re*t) : ℂ) + β*(z-α*t) := by
    rw [Complex.ofReal_add s (α.re*t), Complex.ofReal_mul, mul_sub, ← mul_assoc, hβα]
    ring
  have hnorm : ‖(s : ℂ)+β*z‖ ≤ s+α.re*t+‖β‖*‖E n‖ := by
    rw [heq]
    apply (norm_add_le ..).trans
    rw [Complex.norm_real, Real.norm_of_nonneg (hs t (htR.trans hnQ)), norm_mul]
    gcongr
  have hre : α.re * t - z.re ≤ ‖E n‖ := by
    have h := (Complex.abs_re_le_norm (z-α*t)).trans hzt
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    linarith [(abs_le.mp h).1]
  exact ⟨z, hz, by linarith⟩

/-- A perturbation of a real-line-valued Hermitian family has an eigenvalue
above every strict lower threshold at the support endpoint. -/
theorem eventually_exists_re_gt_of_nonnormal_trace_moments
    (α : ℂ) (hα : α ≠ 0) (hherm : ∀ n, (Q n).IsHermitian)
    {R : ℝ} (hR : 0 ≤ R) (hQ : ∀ᶠ n in atTop, ‖Q n‖ ≤ R)
    (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hf : Measurable f) (hfR : ∀ᵐ x ∂μ, |f x| ≤ R)
    (hm : ∀ k : ℕ, Tendsto (fun n => normalizedTrace ((Q n)^k)) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ)))
    {l b : ℝ} (hlb : l < b) (hmass : 0 < μ.real {x | b ≤ α.re * f x}) :
    ∀ᶠ n in atTop, ∃ z ∈ spectrum ℂ (α • Q n + E n), l < z.re := by
  apply eventually_exists_re_gt_of_affine_norm_detection Q E α hα hherm hR hQ hE hfR _ hlb hmass
  intro s a b hn ha hab hb
  have hi (k : ℕ) : Integrable (fun x => f x ^ k) μ :=
    Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (R^k) <| hfR.mono fun x hx => by
      simpa only [norm_pow, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx k
  let β := (α.re : ℂ) / α
  have hm' := affine_linearMap_moments Q E (fun n => normalizedTraceLinear (D n))
    (fun _ X => norm_normalizedTrace_le X) α β α.re s (div_mul_cancel₀ _ hα) hQ hE hi hm
  have ht := eventually_exists_norm_gt_of_trace_moments
    (I := fun _ => Unit) (D := fun n _ => D n)
    (fun n _ => (s : ℂ) • 1 + β • (α • Q n + E n)) (fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun _ => by simp) (μ := μ)
    (measurable_const.add (measurable_const.mul hf)) hn
    (fun k => (hm' k).1) (fun k => by simpa [normalizedTraceLinear_apply] using (hm' k).2) ha hab hb
  exact ht.mono fun _ ⟨_, hz⟩ => hz

/-- The order bound above and spectral witnesses below determine the
spectral endpoint. The lower witnesses may come from any family of states. -/
theorem tendsto_spectralAbscissa_of_lower_witnesses (α : ℂ)
    (hherm : ∀ n, (Q n).IsHermitian) {m : ℝ}
    (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hlower : ∀ l < m, ∀ᶠ n in atTop, ∃ z ∈ spectrum ℂ (α • Q n + E n), l < z.re)
    (hupper : ∀ b > m, ∀ᶠ n in atTop, α.re • Q n ≤ b • (1 : Matrix (D n) (D n) ℂ)) :
    Tendsto (fun n => sSup (Complex.re '' spectrum ℂ (α • Q n + E n))) atTop (𝓝 m) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [hlower l hl] with n hn
    obtain ⟨z, hz, hlz⟩ := hn
    exact hlz.trans_le ((isGreatest_sSup_matrix_spectrum _ Complex.continuous_re).2 ⟨z, hz, rfl⟩)
  · intro u hu
    obtain ⟨b, hmb, hbu⟩ := exists_between hu
    filter_upwards [hupper b hmb, hE.eventually_lt_const (sub_pos.mpr hbu)] with n hn he
    obtain ⟨z, hz, heq⟩ := (isGreatest_sSup_matrix_spectrum (α • Q n + E n) Complex.continuous_re).1
    obtain ⟨t, -, ht, hbound⟩ := exists_rayleigh_of_mem_spectrum (hherm n) α hz
    have h := (Complex.re_le_norm (z-α*t)).trans ht
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    exact heq.symm.trans_lt (by linarith [hbound _ _ hn])

/-- The nonnormal spectral-abscissa limit of the manuscript. The endpoint
mass assumption expresses membership in the support of the limiting symbol
law. The one-sided matrix-order assumption is the cutoff upper bound applied
to the real part of the symbol. -/
theorem tendsto_spectralAbscissa_nonnormal (α : ℂ) (hα : α ≠ 0)
    (hherm : ∀ n, (Q n).IsHermitian) {R m : ℝ} (hR : 0 ≤ R)
    (hQ : ∀ᶠ n in atTop, ‖Q n‖ ≤ R) (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hf : Measurable f) (hfR : ∀ᵐ x ∂μ, |f x| ≤ R)
    (hm : ∀ k : ℕ, Tendsto (fun n => normalizedTrace ((Q n)^k)) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ)))
    (hsupp : ∀ b < m, 0 < μ.real {x | b ≤ α.re * f x})
    (hupper : ∀ b > m, ∀ᶠ n in atTop, α.re • Q n ≤ b • (1 : Matrix (D n) (D n) ℂ)) :
    Tendsto (fun n => sSup (Complex.re '' spectrum ℂ (α • Q n + E n))) atTop (𝓝 m) := by
  apply tendsto_spectralAbscissa_of_lower_witnesses Q E α hherm hE _ hupper
  intro l hl
  obtain ⟨b, hlb, hbm⟩ := exists_between hl
  exact eventually_exists_re_gt_of_nonnormal_trace_moments Q E α hα hherm hR hQ hE
    hf hfR hm hlb (hsupp b hbm)

/-- For a continuous symbol on a compact probability space of full support,
the endpoint is the maximum over the entire space. -/
theorem tendsto_spectralAbscissa_of_compact_fullSupport
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [BorelSpace Ω] [μ.IsOpenPosMeasure]
    (α : ℂ) (hα : α ≠ 0) (hherm : ∀ n, (Q n).IsHermitian)
    {R : ℝ} (hQ : ∀ᶠ n in atTop, ‖Q n‖ ≤ R) (hE : Tendsto (fun n => ‖E n‖) atTop (𝓝 0))
    (hf : Continuous f)
    (hm : ∀ k : ℕ, Tendsto (fun n => normalizedTrace ((Q n)^k)) atTop
      (𝓝 ((∫ x, f x ^ k ∂μ : ℝ) : ℂ)))
    (hupper : ∀ b > sSup (range fun x => α.re * f x),
      ∀ᶠ n in atTop, α.re • Q n ≤ b • (1 : Matrix (D n) (D n) ℂ)) :
    Tendsto (fun n => sSup (Complex.re '' spectrum ℂ (α • Q n + E n))) atTop
      (𝓝 (sSup (range fun x => α.re * f x))) := by
  obtain ⟨K, hK⟩ := (isCompact_range hf.abs).bddAbove
  have hp : 0 ≤ K := (abs_nonneg _).trans (hK (mem_range_self (Classical.arbitrary Ω)))
  apply tendsto_spectralAbscissa_nonnormal Q E α hα hherm (hp.trans (le_max_right R K))
    (hQ.mono fun _ hn => hn.trans (le_max_left R K)) hE hf.measurable
    (Eventually.of_forall fun x => (hK (mem_range_self x)).trans (le_max_right R K)) hm _ hupper
  intro b hb
  have hc : Continuous (fun x => α.re * f x) := continuous_const.mul hf
  obtain ⟨x, hx⟩ := (isCompact_range hc).sSup_mem (range_nonempty _)
  have hopen := (isOpen_Ioi.preimage hc).measure_pos μ
    (show ((fun x => α.re * f x) ⁻¹' Ioi b).Nonempty from ⟨x, hb.trans_eq hx.symm⟩)
  apply ENNReal.toReal_pos _ (measure_ne_top μ _)
  exact (hopen.trans_le (measure_mono (fun _ hz => le_of_lt hz))).ne'

end Varying

end Marcinkiewicz
