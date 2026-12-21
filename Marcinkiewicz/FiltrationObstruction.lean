module

public import Marcinkiewicz.ContractingTuple

/-! # A finite-dimensional witness to every failure of the second filtration bound -/

public section

namespace Marcinkiewicz

open Set Filter Topology MvPolynomial FiniteCutoff
attribute [local instance] LieRing.ofAssociativeRing

/-- A tensor of filtration degree greater than two admits a homogeneous Lie
family and a concrete finite-dimensional skew matrix tuple on which its leading
polynomial violates the principal-symbol inequality. -/
theorem exists_failure_of_principal_symbol_of_not_mem_two
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : TensorAlgebra ℝ V) :
    let L := LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ))
    let F : Submodule ℝ (TensorAlgebra ℝ V) := 1 ⊔ L.toSubmodule
    A ∉ F^2 → ∃ (m r : ℕ) (H : Fin r → L) (w : Fin r → ℕ) (p : MvPolynomial (Fin r) ℝ),
      let D := p.weightedTotalDegree w
      let q := weightedHomogeneousComponent w D p
      2 < m ∧ 0 < D ∧ (∀ i, 0 < w i ∧ (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i) ∧
      p.IsHomogeneous m ∧ A - symmetrisationMap H p ∈ F^(m-1) ∧
      ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (_ : Nonempty d)
        (N : V →ₗ[ℝ] Matrix d d ℂ), (∀ v, (N v).conjTranspose = -N v) ∧
        let Y := fun i => (-Complex.I) • TensorAlgebra.lift ℝ N (H i)
        (∀ i, (Y i).IsHermitian) ∧ ¬PrincipalSymbolInequality q w m D (stateCoords Y '' densityMatrices d) := by
  classical
  intro L F hF
  obtain ⟨m, r, H, w, p, hm, _, hmin, hi, hw, hp, hrem, _⟩ :=
    exists_leading_polynomial_of_not_mem_filtration_two A hF
  have hp0 : p ≠ 0 := by
    intro he
    exact hmin (by simpa [he] using hrem)
  let D := p.weightedTotalDegree w
  let q := weightedHomogeneousComponent w D p
  obtain ⟨hqm, hqw, x, hx⟩ := top_weight_component hp hp0 w
  have hq : q ≠ 0 := fun he => hx (by change eval x q = 0; simp [he])
  have hpos : ∀ i, 0 < w i := fun i => (hw i).1
  have hD : 0 < D := by
    obtain ⟨t, ht⟩ := support_nonempty.mpr hq
    have ht' : t ≠ 0 := by
      intro he
      have h := hqm (mem_support_iff.mp ht)
      rw [he, map_zero] at h
      omega
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ht'
    exact lt_of_lt_of_le (by omega : 0 < m) (active_weight_bound hqm hqw hpos ht hi).1
  have hwD (i) (hi : i ∈ q.vars) : w i ≤ D := by
    obtain ⟨t, ht, hit⟩ := (mem_vars_iff_mem_support _).mp hi
    have h := (active_weight_bound hqm hqw hpos ht hit).2
    omega
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 1, t^m < 2 :=
    ((continuous_pow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (1:ℝ)^m < 2))
  obtain ⟨η, hηm, hη⟩ := (hnear.and self_mem_nhdsWithin).exists
  obtain ⟨d, fd, dd, nd, N, hN, _, hh, _, hzero, hc⟩ := exists_degree_contracting_tuple H hi w (fun i => (hw i).2) hη
  refine ⟨m, r, H, w, p, hm, hD, hw, hp, hrem, d, fd, dd, nd, N, hN, hh, ?_⟩
  intro hmaster
  exact hm.not_ge (degree_le_two_of_principal_symbol_inequality hq hqm hqw hD hwD
    ((isCompact_densityMatrices d).image (continuous_stateCoords _)) hzero
    (zero_lt_one.trans hη) hηm hc hmaster)

end Marcinkiewicz
