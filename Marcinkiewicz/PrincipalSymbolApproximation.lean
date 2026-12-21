module

public import Marcinkiewicz.CollectivePolynomialLimit

/-! # Simultaneous collective approximation of a tensor and its trace-dual symbol -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open Filter Topology
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {ι V d : Type*} [AddCommGroup V] [Module ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]

private theorem lower_ratio {n m L D : ℕ} {R C : ℝ} (hm : 0 < m)
    (hR : 1 ≤ R) (hn : (n : ℝ) = R^(L+1)) :
    symbolNormalization n R m D * (C * (n : ℝ)^(m-1) * R^L) = C * R⁻¹ * (R^D)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hR' : 0 < R := by linarith
  have hn' : 0 < (n : ℝ) := hn ▸ pow_pos hR' _
  calc
    _ = C * (R^L / n) * (R^D)⁻¹ := by
      simp only [symbolNormalization, Nat.succ_sub_one, pow_succ]
      field_simp
    _ = C * R⁻¹ * (R^D)⁻¹ := by rw [hn, pow_succ]; field_simp

/-- The lower PBW remainder in Proposition 12. Choosing the tensor size
n = R^(L+1) gives a normalized error of order R^(-D-1) for both operators,
uniformly in the phase of the complex dilation. -/
theorem exists_normalized_collective_remainder_bounds (N : V →ₗ[ℝ] Matrix d d ℂ)
    {m : ℕ} (hm : 0 < m) (P : TensorAlgebra ℝ V)
    (hP : P ∈ (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))).toSubmodule)^(m-1)) :
    ∃ (L : ℕ) (C : ℝ), 0 < L ∧ 0 ≤ C ∧ ∀ (D n : ℕ) (s : ℂ), 1 ≤ ‖s‖ → (n : ℝ) = ‖s‖^(L+1) →
      let g := collectiveTuple N n s
      let t := symbolNormalization n ‖s‖ m D
      ‖t • TensorAlgebra.lift ℝ g P‖ ≤ C * ‖s‖⁻¹ * (‖s‖^D)⁻¹ ∧
        ‖t • traceDualOne (tensorMatrixAction g P)‖ ≤ C * ‖s‖⁻¹ * (‖s‖^D)⁻¹ := by
  obtain ⟨L, C, hC, hbound⟩ := exists_collective_filtration_bounds N P hP
  refine ⟨L+1, C, Nat.succ_pos _, hC, ?_⟩
  intro D n s hs hn g t
  have hn' : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by rw [hn]; exact one_le_pow₀ hs)
  have ht : 0 ≤ t := by dsimp [t, symbolNormalization]; positivity
  have bound {x : Matrix (Sites d n) (Sites d n) ℂ}
      (hx : ‖x‖ ≤ C * (n : ℝ)^(m-1) * ‖s‖^L) :
      ‖t • x‖ ≤ C * ‖s‖⁻¹ * (‖s‖^D)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    apply le_of_le_of_eq _ (lower_ratio hm hs hn)
    apply mul_le_mul_of_nonneg_left _ ht
    exact hx.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (Nat.le_succ L)) (by positivity))
  obtain ⟨hl, hr⟩ := hbound n s hn' hs
  exact ⟨bound hl, bound hr⟩

/-- After a common positive normalization, the two full tensor evaluations converge
in operator norm to their respective quantized top-weight symbols. The number of
tensor sites grows fast enough to suppress the lower PBW remainder. -/
theorem tendsto_normalized_collective_errors
    (N : V →ₗ[ℝ] Matrix d d ℂ)
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (w : ι → ℕ) (hw : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i)
    (hs : ∀ i, star (TensorAlgebra.lift ℝ N (H i)) = -TensorAlgebra.lift ℝ N (H i))
    (p : MvPolynomial ι ℝ) {m : ℕ} (hm : 0 < m) (hp : p.IsHomogeneous m)
    (A : TensorAlgebra ℝ V)
    (hrest : A - symmetrisationMap H p ∈
      (1 ⊔ (LieSubalgebra.lieSpan ℝ _ (Set.range (TensorAlgebra.ι ℝ))).toSubmodule)^(m-1))
    (u : ℂ) (hu : ‖u‖ = 1) :
    let D := p.weightedTotalDegree w
    let q := MvPolynomial.weightedHomogeneousComponent w D p
    ∃ (ν : ℕ → ℕ) (R : ℕ → ℝ), Tendsto ν atTop atTop ∧ Tendsto R atTop atTop ∧
      (∀ j, 0 < symbolNormalization (ν j) (R j) m D) ∧
      Tendsto (fun j => ‖symbolNormalization (ν j) (R j) m D • TensorAlgebra.lift ℝ
        (collectiveTuple N (ν j) ((R j : ℂ)*u)) A -
        (Complex.I ^ m * u ^ D) • symmetrisedMatrixPolynomial
          (fun i => collectiveMean (observable (TensorAlgebra.lift ℝ N (H i))) (ν j)) q‖)
        atTop (𝓝 0) ∧
      Tendsto (fun j => ‖symbolNormalization (ν j) (R j) m D • traceDualOne
        (tensorMatrixAction (collectiveTuple N (ν j) ((R j : ℂ)*u)) A) -
        symmetrisedMatrixPolynomial
          (fun i => phaseCoefficient u (w i) • collectiveMean
            (observable (TensorAlgebra.lift ℝ N (H i))) (ν j)) q‖) atTop (𝓝 0) := by
  let D := p.weightedTotalDegree w
  let P := A - symmetrisationMap H p
  obtain ⟨L, C, _, hC, hbound⟩ := exists_normalized_collective_remainder_bounds N hm P hrest
  obtain ⟨K, _, hpoly⟩ := normalized_collective_polynomial_bounds N H w hw hs p hm hp u hu
  let R := fun j : ℕ => ((j+1 : ℕ) : ℝ)
  let ν := fun j : ℕ => (j+1)^(L+1)
  have hR (j) : 1 ≤ R j := by dsimp [R]; exact_mod_cast Nat.le_add_left 1 j
  have hν (j) : 0 < ν j := pow_pos (Nat.succ_pos j) _
  have hνeq (j) : (ν j : ℝ) = R j ^ (L+1) := by simp [ν, R]
  have hsucc (j) : j + 1 ≤ ν j := by
    simpa only [pow_one] using pow_le_pow_right₀ (a := j+1) (by omega) (show 1 ≤ L+1 by omega)
  have hRtop : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine ⟨ν, R, tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun j hj =>
    hj.trans ((Nat.le_succ j).trans (hsucc j))), hRtop, fun j => ?_, ?_⟩
  · have := hR j
    have := hν j
    dsimp [symbolNormalization]
    positivity
  have hfull (j : ℕ) := by
    let n := ν j
    let r := R j
    let t := symbolNormalization n r m D
    let s : ℂ := (r : ℂ)*u
    have hr : 1 ≤ r := hR j
    have hs' : ‖s‖ = r := by
      simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r),
        hu, mul_one]
    have hn : 0 < n := hν j
    have hb := hbound D n s (hs' ▸ hr) (by rw [hs']; exact hνeq j)
    have hq := hpoly n r hn hr (by change ((j+1 : ℕ) : ℝ) ≤ (ν j : ℝ); exact_mod_cast hsucc j)
    dsimp only at hb hq
    rw [hs'] at hb
    let g := collectiveTuple N n s
    have hscaled : C * r⁻¹ * (r^D)⁻¹ ≤ C*r⁻¹ :=
      mul_le_of_le_one_right (mul_nonneg hC (inv_nonneg.mpr (zero_le_one.trans hr)))
        (inv_le_one_of_one_le₀ (one_le_pow₀ hr))
    have hlin {x y v : Matrix (Sites d n) (Sites d n) ℂ}
        (hx : ‖t • x‖ ≤ C*r⁻¹) (hy : ‖t • y - v‖ ≤ K*r⁻¹) :
        ‖t • (x+y) - v‖ ≤ (C+K)*r⁻¹ := by
      rw [smul_add, add_sub_assoc, add_mul]
      exact (norm_add_le ..).trans (add_le_add hx hy)
    have hA : P + symmetrisationMap H p = A := sub_add_cancel _ _
    have hdual : traceDualOne ((tensorMatrixAction g) A) =
        traceDualOne ((tensorMatrixAction g) P) + traceDualOne ((tensorMatrixAction g) (symmetrisationMap H p)) := by
      rw [← hA, map_add]
      exact map_add traceDualOneLinear _ _
    have hB := hlin (hb.1.trans hscaled) hq.1
    have hF := hlin (hb.2.trans hscaled) hq.2
    rw [← map_add, hA] at hB
    rw [← hdual] at hF
    exact And.intro hB hF
  have hlim : Tendsto (fun j => (C+K)*(R j)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hRtop).const_mul (C+K)
  exact ⟨squeeze_zero (fun _ => norm_nonneg _) (fun j => (hfull j).1) hlim,
    squeeze_zero (fun _ => norm_nonneg _) (fun j => (hfull j).2) hlim⟩

end Marcinkiewicz.FiniteCutoff
