module

public import Marcinkiewicz.CollectiveTraceSymbol

/-! # Normalized leading words and suppression of lower tensor weights -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {ι V d : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]

/-- The intensive normalization for a term with PBW degree m and tensor weight D. -/
noncomputable def symbolNormalization (n : ℕ) (R : ℝ) (m D : ℕ) : ℝ := ((n : ℝ)^m * R^D)⁻¹

private theorem scale_ratio {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) (k D h : ℕ) :
    symbolNormalization n R k D * ((n : ℝ)^k * R^h) = R^h / R^D := by
  dsimp [symbolNormalization]
  field_simp

private theorem small_weight_ratio {R : ℝ} (hR : 1 ≤ R) {h D : ℕ} (hlt : h < D) :
    R ^ h / R ^ D ≤ R⁻¹ := by
  rw [← one_div, div_le_div_iff₀ (pow_pos (by linarith) _) (by linarith), one_mul, ← pow_succ]
  exact pow_le_pow_right₀ hR hlt

private theorem normalized_error_bound {k n D h : ℕ} (hk : 0 < k) (hn : 0 < n)
    {R C : ℝ} (hR : 1 ≤ R) (hRn : R ≤ n) (hC : 0 ≤ C) (hD : h ≤ D) :
    symbolNormalization n R k D * (C * (n : ℝ)^(k-1) * R^h) ≤ C * R⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR' : 0 < R := by linarith
  calc
    _ = C * ((R^h / R^D) * (n : ℝ)⁻¹) := by simp only [symbolNormalization, Nat.succ_sub_one, pow_succ]; field_simp
    _ ≤ C * (1 * R⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul ((div_le_one (pow_pos hR' _)).mpr (pow_le_pow_right₀ hR hD))
        (inv_anti₀ hR' hRn) (inv_nonneg.mpr hn'.le) zero_le_one
    _ = _ := by rw [one_mul]

/-- For a fixed word, normalization leaves precisely its leading tensor weight.
The error is O(1/R) as long as R ≤ n. Both errors use the same constant. -/
theorem normalized_collective_word_bounds
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (deg : ι → ℕ) (hdeg : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ deg i)
    (hs : ∀ i, star (TensorAlgebra.lift ℝ N (H i)) = -TensorAlgebra.lift ℝ N (H i))
    (w : List ι) (hw : 0 < w.length) (D : ℕ) (hD : (w.map deg).sum ≤ D)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (R : ℝ), 0 < n → 1 ≤ R → R ≤ n →
      let X := fun i => TensorAlgebra.lift ℝ N (H i)
      let Y := fun i => collectiveMean (observable (X i)) n
      let g := collectiveTuple N n ((R : ℂ)*u)
      let P := symmetrisedProduct (w.map H)
      let t := symbolNormalization n R w.length D
      let B := (Complex.I ^ w.length * u ^ D) • symmetrisedMatrixProduct Y w
      let Q := symmetrisedMatrixProduct (fun i => phaseCoefficient u (deg i) • Y i) w
      ‖t • TensorAlgebra.lift ℝ g P - (if (w.map deg).sum = D then B else 0)‖ ≤ C * R⁻¹ ∧
        ‖t • traceDualOne (tensorMatrixAction g P) - (if (w.map deg).sum = D then Q else 0)‖ ≤ C * R⁻¹ := by
  let X := fun i => TensorAlgebra.lift ℝ N (H i)
  let a := fun i => ‖observable (X i)‖
  let b := fun i => ‖phaseCoefficient u (deg i)‖ * a i
  let h := (w.map deg).sum
  let k := w.length
  let K := (w.length.choose 2 : ℝ) * (w.map (fun i => 2 * ‖X i‖)).prod
  have hK : 0 ≤ K := mul_nonneg (by positivity) (List.prod_nonneg (fun _ hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; positivity))
  let C := K + (w.map a).prod + (w.map b).prod
  have ha : 0 ≤ (w.map a).prod := List.prod_nonneg fun _ hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
  have hb : 0 ≤ (w.map b).prod := List.prod_nonneg fun _ hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨C, by dsimp [C]; positivity, fun n R hn hR hRn => ?_⟩
  let t := symbolNormalization n R k D
  let Y := fun i => collectiveMean (observable (X i)) n
  let B := (Complex.I ^ k * u ^ h) • symmetrisedMatrixProduct Y w
  let Q := symmetrisedMatrixProduct (fun i => phaseCoefficient u (deg i) • Y i) w
  let g := collectiveTuple N n ((R : ℂ)*u)
  let P := symmetrisedProduct (w.map H)
  let F := traceDualOne (tensorMatrixAction g P)
  have hY i : ‖Y i‖ ≤ a i := norm_collectiveMean_le _ _
  have hB : ‖B‖ ≤ (w.map a).prod := by
    simp only [B, norm_smul, norm_mul, norm_pow, Complex.norm_I, hu, one_pow, one_mul]
    exact norm_symmetrisedMatrixProduct_le Y a hY w
  have hQ : ‖Q‖ ≤ (w.map b).prod :=
    norm_symmetrisedMatrixProduct_le _ b (fun i => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hY i) (norm_nonneg _)) w
  have hR' : 0 < R := by linarith
  have ht : 0 ≤ t := by dsimp [t, symbolNormalization]; positivity
  have rawB : TensorAlgebra.lift ℝ g P = ((n : ℝ)^k * R^h) • B := by
    rw [lift_collective_symmetrised_word N H deg hdeg w hn]
    change _ = _ • ((Complex.I^k * u^h) • symmetrisedMatrixProduct Y w)
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    simp only [k, h, mul_pow]
    ring
  have ratio := scale_ratio hn hR' k D h
  have hB' : t • TensorAlgebra.lift ℝ g P = (R^h / R^D) • B := by rw [rawB, smul_smul, ratio]
  have hF : ‖t • F - (R^h / R^D) • Q‖ ≤ K * R⁻¹ := by
    rw [← ratio, ← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (norm_traceDualOne_collective_word_sub_symbol_le N H deg hdeg hs w hn hR'.le hu) ht).trans
      (normalized_error_bound hw hn hR hRn hK hD)
  by_cases he : h = D
  · have hgoal : (w.map deg).sum = D := he
    simp only [hgoal, ↓reduceIte]
    rw [← he, div_self (pow_ne_zero _ hR'.ne'), one_smul] at hB' hF
    constructor
    · change ‖t • TensorAlgebra.lift ℝ g P - (Complex.I^k * u^D) • _‖ ≤ _
      rw [← he, hB', sub_self, norm_zero]
      exact mul_nonneg (by dsimp [C]; positivity) (inv_nonneg.mpr hR'.le)
    · exact hF.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (inv_nonneg.mpr hR'.le))
  · have hgoal : (w.map deg).sum ≠ D := he
    simp only [hgoal, ↓reduceIte, sub_zero]
    have hr : R^h / R^D ≤ R⁻¹ := small_weight_ratio hR (lt_of_le_of_ne hD he)
    have hr0 : 0 ≤ R^h / R^D := by positivity
    constructor
    · change ‖t • TensorAlgebra.lift ℝ g P‖ ≤ C * R⁻¹
      rw [hB', norm_smul, Real.norm_of_nonneg hr0, mul_comm C]
      exact mul_le_mul hr (hB.trans (by dsimp [C]; linarith)) (norm_nonneg _) (inv_nonneg.mpr hR'.le)
    · calc
        ‖t • F‖ ≤ ‖t • F - (R^h / R^D) • Q‖ + ‖(R^h / R^D) • Q‖ := norm_le_norm_sub_add _ _
        _ ≤ K * R⁻¹ + R⁻¹ * (w.map b).prod := by
          apply add_le_add hF
          rw [norm_smul, Real.norm_of_nonneg hr0]
          exact mul_le_mul hr hQ (norm_nonneg _) (inv_nonneg.mpr hR'.le)
        _ ≤ C * R⁻¹ := by dsimp [C]; nlinarith [mul_nonneg ha (inv_nonneg.mpr hR'.le)]

end Marcinkiewicz.FiniteCutoff
