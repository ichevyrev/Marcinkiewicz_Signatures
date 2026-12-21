module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Marcinkiewicz.LeadingSymbol
public import Marcinkiewicz.SineDilation
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.IntervalCases

/-! # Excluding higher degrees from the principal-symbol inequality -/

@[expose] public section

namespace Marcinkiewicz

open Set Filter Topology Real MvPolynomial
variable {ι : Type*}

private theorem eval_uniform_dilation {p : MvPolynomial ι ℝ} {m : ℕ} (hm : p.IsHomogeneous m)
    (r : ℝ) (x : ι → ℝ) : eval (fun i => r * x i) p = r ^ m * eval x p := by
  simpa only [Pi.one_apply, pow_one] using eval_weighted_dilation (w := 1) hm r x

/-- Every ray enters a neighbourhood of zero at a strictly positive scale. -/
private theorem exists_pos_dilation_mem {K : Set (ι → ℝ)} (hK : K ∈ 𝓝 0) (x : ι → ℝ) :
    ∃ r : ℝ, 0 < r ∧ (fun i => r * x i) ∈ K := by
  have hc : Continuous (fun r : ℝ => fun i => r * x i) := by fun_prop
  have hlim : Tendsto (fun r : ℝ => fun i => r * x i) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 (fun _ : ι => (0 : ℝ)))
    simpa using (hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (hr.and (hlim hK)).exists

/-- The factor on the left of the principal-symbol inequality, before multiplication by 2. -/
noncomputable def symbolPhase (m D : ℕ) (θ : ℝ) : ℝ :=
  (Complex.I ^ m).re * cos (D * θ) - (Complex.I ^ m).im * sin (D * θ)

/-- Pointwise form of the paper's maximum inequality. On a compact body, a maximizer
for the right-hand side supplies the witness for each point on the left. -/
def PrincipalSymbolInequality (p : MvPolynomial ι ℝ) (w : ι → ℕ) (m D : ℕ)
    (K : Set (ι → ℝ)) : Prop :=
  ∀ (θ : ℝ), ∀ x ∈ K, ∃ y ∈ K,
    2 * symbolPhase m D θ * eval x p ≤ eval (fun i => -2 * sin (w i * θ) * y i) p

private theorem sine_eval_bound {p : MvPolynomial ι ℝ} (w : ι → ℕ) {m : ℕ}
    (hm : p.IsHomogeneous m) {K : Set (ι → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ y ∈ K,
      eval (fun i => -2 * sin (w i * θ) * y i) p ≤ C * |θ| ^ m := by
  let L (a : ℝ × (ι → ℝ)) (i : ι) := -2 * (w i : ℝ) * sinc (w i * a.1) * a.2 i
  have hcont : Continuous L := by
    apply continuous_pi
    intro i
    exact ((continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_fst))).mul
      ((continuous_apply i).comp continuous_snd))
  obtain ⟨C, hbound⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    ((continuous_eval p).comp hcont).continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro θ hθ y hy
  have hfun : (fun i => -2 * sin (w i * θ) * y i) = (fun i => θ * L (θ,y) i) := by
    funext i
    have hs (z : ℝ) : sin z = z * sinc z := by
      by_cases hz : z = 0
      · simp [hz]
      · rw [sinc_of_ne_zero hz]; field_simp
    dsimp [L]
    rw [hs]
    ring
  rw [hfun, eval_uniform_dilation hm]
  calc
    _ ≤ |θ^m * eval (L (θ,y)) p| := le_abs_self _
    _ = |θ|^m * |eval (L (θ,y)) p| := by rw [abs_mul, abs_pow]
    _ ≤ |θ|^m * max C 0 := mul_le_mul_of_nonneg_left
      ((hbound (θ,y) ⟨hθ,hy⟩).trans (le_max_left _ _)) (pow_nonneg (abs_nonneg _) _)
    _ = _ := mul_comm _ _

/-- For a purely imaginary phase at zero the master inequality forces the
polynomial to vanish. The right side vanishes to at least second order,
while the derivative of the left side detects each value of the symbol. -/
theorem symbol_eq_zero_of_imaginary_phase {p : MvPolynomial ι ℝ} {w : ι → ℕ}
    {m D : ℕ} (hm : p.IsHomogeneous m) (hm2 : 2 ≤ m) (hD : 0 < D)
    (hre : (Complex.I ^ m).re = 0) (him : (Complex.I ^ m).im ≠ 0)
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hzero : K ∈ 𝓝 0)
    (hmaster : PrincipalSymbolInequality p w m D K) : p = 0 := by
  obtain ⟨C, hC, hbound⟩ := sine_eval_bound w hm hK
  have onK (x : ι → ℝ) (hx : x ∈ K) : eval x p = 0 := by
    let c := -2 * (Complex.I ^ m).im * eval x p
    let f (θ : ℝ) := c * sin (D * θ) - C * θ^2
    have hmax : IsLocalMax f 0 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with θ hθ
      obtain ⟨y, hy, hxy⟩ := hmaster θ x hx
      have h := hxy.trans (hbound θ hθ y hy)
      have hθ' : |θ| ≤ 1 := abs_le.mpr hθ
      have hb := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg θ) hθ' hm2) hC
      rw [sq_abs] at hb
      have hh := h.trans hb
      dsimp [symbolPhase] at hh
      rw [hre] at hh
      simp [f, c]
      nlinarith
    have hder : HasDerivAt f (c * D) 0 := by
      have hlin := (hasDerivAt_id (0 : ℝ)).const_mul (D : ℝ)
      convert! ((hlin.sin.const_mul c).sub (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul C)) using 1
      simp
    have he := hmax.hasDerivAt_eq_zero hder
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr hD.ne'))).resolve_left
      (mul_ne_zero (by norm_num) him)
  apply MvPolynomial.funext
  intro x
  obtain ⟨r, hr, hmem⟩ := exists_pos_dilation_mem hzero x
  have hx := onK _ hmem
  rw [eval_uniform_dilation hm] at hx
  simpa using (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hr.ne')

/-- Setting the angle to zero controls the sign of the polynomial on the
whole dual space by homogeneity. -/
theorem signed_eval_nonpos_of_master {p : MvPolynomial ι ℝ} {w : ι → ℕ} {m D : ℕ}
    (hm : p.IsHomogeneous m) (hm0 : 0 < m) {K : Set (ι → ℝ)} (hzero : K ∈ 𝓝 0)
    (hmaster : PrincipalSymbolInequality p w m D K) (x : ι → ℝ) :
    (Complex.I ^ m).re * eval x p ≤ 0 := by
  obtain ⟨r, hr, hmem⟩ := exists_pos_dilation_mem hzero x
  obtain ⟨_, _, h⟩ := hmaster 0 _ hmem
  have hp0 : eval (fun _ : ι => (0 : ℝ)) p = 0 := by
    simpa [zero_pow hm0.ne'] using eval_uniform_dilation hm 0 x
  simp only [symbolPhase, mul_zero, cos_zero, sin_zero, mul_one, sub_zero, zero_mul,
    hp0, eval_uniform_dilation hm] at h
  have hpos := pow_pos hr m
  by_contra! hcon
  nlinarith [mul_pos hpos hcon]

private theorem master_at_pi_div {p : MvPolynomial ι ℝ} {w : ι → ℕ} {m D : ℕ}
    (hD : 0 < D) {K : Set (ι → ℝ)} (hmaster : PrincipalSymbolInequality p w m D K)
    (x : ι → ℝ) (hx : x ∈ K) :
    ∃ y ∈ K, -2 * (Complex.I ^ m).re * eval x p ≤
      eval (fun i => -(2 * sin (π * w i / D)) * y i) p := by
  obtain ⟨y, hy, h⟩ := hmaster (π / D) x hx
  refine ⟨y,hy, ?_⟩
  have harg (i : ι) : (w i : ℝ) * (π / D) = π * w i / D := by ring
  have hθ : (D : ℝ) * (π / D) = π := by field_simp
  simpa [symbolPhase, hθ, harg, neg_mul, mul_neg] using h

/-- A positive real phase at zero is incompatible with a nonzero leading symbol. -/
theorem symbol_eq_zero_of_positive_real_phase {p : MvPolynomial ι ℝ} {w : ι → ℕ}
    {m D : ℕ} (hm : p.IsHomogeneous m) (hm0 : 0 < m) (hD : 0 < D)
    (hre : (Complex.I ^ m).re = 1) {K : Set (ι → ℝ)} (hzero : K ∈ 𝓝 0)
    (hmaster : PrincipalSymbolInequality p w m D K) : p = 0 := by
  have hsign (x : ι → ℝ) : eval x p ≤ 0 := by
    simpa [hre] using signed_eval_nonpos_of_master hm hm0 hzero hmaster x
  apply MvPolynomial.funext
  intro x
  obtain ⟨r, hr, hx⟩ := exists_pos_dilation_mem hzero x
  obtain ⟨y, _, hxy⟩ := master_at_pi_div hD hmaster _ hx
  have h := hxy.trans (hsign _)
  rw [hre, eval_uniform_dilation hm] at h
  have hp := pow_pos hr m
  simp only [map_zero]
  apply le_antisymm (hsign x)
  by_contra! he
  nlinarith [mul_neg_of_pos_of_neg hp he]

/-- A degreewise contraction of K lies in ηK. Equal tensor degrees receive
the same multiplier. Only the degrees present in the coordinates matter. -/
def DegreeContractions (w : ι → ℕ) (K : Set (ι → ℝ)) (η : ℝ) : Prop :=
  ∀ c : ℕ → ℝ, (∀ i, c (w i) ∈ Icc 0 1) → ∀ y ∈ K,
    ∃ z ∈ K, ∀ i, c (w i) * y i = η * z i

/-- The even degrees that are 2 modulo 4 are excluded by the sine majorant
and a degreewise contraction. -/
theorem symbol_eq_zero_of_negative_real_phase {p : MvPolynomial ι ℝ} {w : ι → ℕ}
    {m D : ℕ} (hm : p.IsHomogeneous m) (hw : p.IsWeightedHomogeneous w D)
    (hm6 : 6 ≤ m) (heven : Even m) (hD : 0 < D) (hwD : ∀ i ∈ p.vars, w i ≤ D)
    (hre : (Complex.I ^ m).re = -1) {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hzero : K ∈ 𝓝 0) {η : ℝ} (hη : 0 < η) (hηm : η ^ m < 2)
    (hcontract : DegreeContractions w K η) (hmaster : PrincipalSymbolInequality p w m D K) :
    p = 0 := by
  have hm0 : 0 < m := by omega
  have hsign (x : ι → ℝ) : 0 ≤ eval x p := by
    simpa [hre] using signed_eval_nonpos_of_master hm hm0 hzero hmaster x
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨0, mem_of_mem_nhds hzero⟩ (continuous_eval p).continuousOn
  obtain ⟨r, s, hr, hs, hscale, hmaj⟩ := exists_sine_degree_majorant (by omega : 1 < m) hD
  let b (h : ℕ) := 2 * sin (π * h / D)
  let c (h : ℕ) := if h ≤ D then b h / (r * s ^ h) else 0
  have hc (i : ι) : c (w i) ∈ Icc 0 1 := by
    by_cases h : w i ≤ D
    · simp only [c, ite_eq_left h]
      have hd : (0 : ℝ) < D := by exact_mod_cast hD
      have hle : (w i : ℝ) ≤ D := by exact_mod_cast h
      have hπ : π * w i / D ≤ π := (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hle pi_pos.le)
      exact ⟨div_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by positivity) hπ))
        (mul_nonneg hr.le (pow_nonneg hs.le _)),
        (div_le_one (mul_pos hr (pow_pos hs _))).mpr (hmaj _ (h))⟩
    · simp [c, h]
  obtain ⟨y, hy, hxy⟩ := master_at_pi_div hD hmaster x hx
  obtain ⟨z, hz, heq⟩ := hcontract c hc y hy
  have hcoord (i : ι) (hi : i ∈ p.vars) : -(b (w i)) * y i = (-r) * s ^ w i * (η * z i) := by
    rw [← heq]
    simp only [c, ite_eq_left (hwD i hi)]
    field_simp [hr.ne', hs.ne']
  change -2 * (Complex.I^m).re * eval x p ≤ eval (fun i => -(b (w i)) * y i) p at hxy
  have hev : eval (fun i => -(b (w i)) * y i) p = eval (fun i => (-r) * s ^ w i * (η * z i)) p :=
    eval₂Hom_congr' rfl (fun i hi _ => hcoord i hi) rfl
  rw [hev] at hxy
  rw [eval_bihomogeneous_dilation hm hw, eval_uniform_dilation hm, heven.neg_pow, hscale, hre] at hxy
  have hle := mul_le_mul_of_nonneg_right (sine_degree_factor_le_one hm6)
    (mul_nonneg (pow_nonneg hη.le m) (hsign z))
  have hzle : eval z p ≤ eval x p := hmax hz
  have hmle := mul_le_mul_of_nonneg_left hzle (pow_nonneg hη.le m)
  have hvan : eval x p = 0 := by
    by_contra hn
    have hpos := (hsign x).lt_of_ne' hn
    nlinarith [mul_pos (sub_pos.mpr hηm) hpos]
  apply MvPolynomial.funext
  intro v
  obtain ⟨t, ht, htv⟩ := exists_pos_dilation_mem hzero v
  have hzv := (hmax htv).trans_eq hvan
  change eval (fun i => t * v i) p ≤ 0 at hzv
  rw [eval_uniform_dilation hm] at hzv
  simp only [map_zero]
  exact le_antisymm (nonpos_of_mul_nonpos_right hzv (pow_pos ht _)) (hsign v)

/-- Assuming the principal-symbol inequality on a compact neighbourhood of
zero with sufficiently small degree-contraction loss, the leading degree
of a nonzero bihomogeneous polynomial is at most two. -/
theorem degree_le_two_of_principal_symbol_inequality {p : MvPolynomial ι ℝ} (hp : p ≠ 0)
    {w : ι → ℕ} {m D : ℕ} (hm : p.IsHomogeneous m) (hw : p.IsWeightedHomogeneous w D)
    (hD : 0 < D) (hwD : ∀ i ∈ p.vars, w i ≤ D) {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hzero : K ∈ 𝓝 0) {η : ℝ} (hη : 0 < η) (hηm : η ^ m < 2)
    (hc : DegreeContractions w K η) (hmaster : PrincipalSymbolInequality p w m D K) :
    m ≤ 2 := by
  by_contra! h
  have hp4 := Complex.I_pow_eq_pow_mod m
  have hm4 : m % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases v : m % 4
  · exact hp (symbol_eq_zero_of_positive_real_phase hm (by omega) hD (by simp [hp4]) hzero hmaster)
  · exact hp (symbol_eq_zero_of_imaginary_phase hm (by omega) hD (by simp [hp4])
      (by simp [hp4]) hK hzero hmaster)
  · have heven : Even m := Nat.even_iff.mpr (by omega)
    exact hp (symbol_eq_zero_of_negative_real_phase hm hw (by omega) heven hD hwD (by simp [hp4])
      hK hzero hη hηm hc hmaster)
  · exact hp (symbol_eq_zero_of_imaginary_phase hm (by omega) hD (by simp [hp4])
      (by simp [hp4]) hK hzero hmaster)

end Marcinkiewicz
