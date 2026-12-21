module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convex support bounds for finite tensor representations

A sum of one-site support norms is the support function appropriate to independent
tensor factors. Gaussian mixing of homogeneous degrees makes this norm nearly
invariant under all degreewise contractions, without an inner-product assumption
on the one-site norm.
-/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- The coefficient of the degree `h` block in the normalized site `s`. -/
noncomputable def degreeKernel (T : ℝ) (s h : Fin n) : ℝ :=
  Real.exp (-T * ((s.val : ℝ) - h.val) ^ 2)

theorem degreeKernel_self (T : ℝ) (s : Fin n) : degreeKernel T s s = 1 := by
  simp [degreeKernel]

theorem degreeKernel_le {T : ℝ} (hT : 0 ≤ T) {s h : Fin n} (hne : s ≠ h) :
    degreeKernel T s h ≤ Real.exp (-T) := by
  apply Real.exp_le_exp.mpr
  have hsq : 1 ≤ ((s.val : ℝ) - h.val) ^ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h₁ : (s.val : ℝ) + 1 ≤ h.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [mul_nonneg (show 0 ≤ (h.val : ℝ) - s.val - 1 by linarith)
        (show 0 ≤ (h.val : ℝ) - s.val + 1 by linarith)]
    · have h₁ : (h.val : ℝ) + 1 ≤ s.val := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith [mul_nonneg (show 0 ≤ (s.val : ℝ) - h.val - 1 by linarith)
        (show 0 ≤ (s.val : ℝ) - h.val + 1 by linarith)]
  nlinarith [mul_nonneg hT (sub_nonneg.mpr hsq)]

/-- Diagonal normalization separates a generator dilation by site, a site weight,
and a rescaling of the homogeneous input coordinates. -/
theorem degreeKernel_factor (T : ℝ) (s h : Fin n) :
    degreeKernel T s h =
      Real.exp (-T * (s.val : ℝ)^2) * Real.exp (2*T*s.val) ^ h.val *
        Real.exp (-T * (h.val : ℝ)^2) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, degreeKernel]
  congr 1
  ring

/-- The support gauge for the product of independent single-site dual norm balls. -/
noncomputable def degreeSupport (T : ℝ) (x : Fin n → X) : ℝ :=
  ∑ s, ‖∑ h, degreeKernel T s h • x h‖

private theorem row_error {T : ℝ} (hT : 0 ≤ T) (x : Fin n → X) (s : Fin n) :
    ‖(∑ h, degreeKernel T s h • x h) - x s‖ ≤ Real.exp (-T) * ∑ h, ‖x h‖ := by
  classical
  have he : (∑ h, degreeKernel T s h • x h) - x s =
      ∑ h ∈ Finset.univ.erase s, degreeKernel T s h • x h := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), degreeKernel_self, one_smul,
      add_sub_cancel_right]
  rw [he, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (g := fun h => Real.exp (-T) * ‖x h‖) ?_).trans
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · intro h hh
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ degreeKernel T s h from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (degreeKernel_le hT (Finset.ne_of_mem_erase hh).symm)
      (norm_nonneg _)

/-- The support differs from the block `ℓ¹` norm by a relative error bounded independently
of the block vectors. -/
theorem degreeSupport_bounds {T : ℝ} (hT : 0 ≤ T) (x : Fin n → X) :
    (1 - n * Real.exp (-T)) * ∑ h, ‖x h‖ ≤ degreeSupport T x ∧
      degreeSupport T x ≤ (1 + n * Real.exp (-T)) * ∑ h, ‖x h‖ := by
  let S := ∑ h, ‖x h‖
  let B := Real.exp (-T) * S
  have ha (s : Fin n) :
      |‖∑ h, degreeKernel T s h • x h‖ - ‖x s‖| ≤ B :=
    (abs_norm_sub_norm_le _ _).trans (row_error hT x s)
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun s _ => (abs_le.mp (ha s)).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun s _ => (abs_le.mp (ha s)).2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hlo hhi
  change _ ≤ ∑ s, ‖∑ h, degreeKernel T s h • x h‖ ∧ _
  dsimp [degreeSupport, B, S] at *
  constructor <;> linarith

/-- Uniform degree-block contraction of the support function. -/
theorem degreeSupport_contract {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η)
    (herr : 1 + n * Real.exp (-T) ≤ η * (1 - n * Real.exp (-T)))
    (c : Fin n → ℝ) (hc : ∀ h, |c h| ≤ 1) (x : Fin n → X) :
    degreeSupport T (fun h => c h • x h) ≤ η * degreeSupport T x := by
  have hsum : (∑ h, ‖c h • x h‖) ≤ ∑ h, ‖x h‖ := by
    apply Finset.sum_le_sum
    intro h _
    simpa only [norm_smul, Real.norm_eq_abs, one_mul] using
      mul_le_mul_of_nonneg_right (hc h) (norm_nonneg (x h))
  calc
    _ ≤ _ := (degreeSupport_bounds hT (fun h => c h • x h)).2
    _ ≤ (1 + n * Real.exp (-T)) * ∑ h, ‖x h‖ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (η * (1 - n * Real.exp (-T))) * ∑ h, ‖x h‖ :=
      mul_le_mul_of_nonneg_right herr (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (degreeSupport_bounds hT x).1 hη

/-- Every prescribed distortion larger than one can be realized by a single choice of
generator dilation, uniformly over all block contractions and all input directions. -/
theorem exists_degreeSupport_contract (n : ℕ) {η : ℝ} (hη : 1 < η) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (c : Fin n → ℝ), (∀ h, |c h| ≤ 1) → ∀ x : Fin n → X,
      degreeSupport T (fun h => c h • x h) ≤ η * degreeSupport T x := by
  have hl : Filter.Tendsto (fun T : ℝ => (1 + η) * n * Real.exp (-T)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((1 + η) * n)
  have he := (hl.eventually_lt_const (show 0 < η - 1 by linarith)).and
    (Filter.eventually_ge_atTop (0 : ℝ))
  obtain ⟨T, ht, hT⟩ := he.exists
  exact ⟨T, hT, fun c hc x => degreeSupport_contract hT (by linarith) (by nlinarith) c hc x⟩

/-- The polar description of the convex body with this support function. -/
def supportBody (T : ℝ) : Set (Module.Dual ℝ (Fin n → X)) :=
  {ξ | ∀ x, |ξ x| ≤ degreeSupport T x}

/-- Every direction attains the stated support on a product of one-site dual balls. -/
theorem exists_attaining_site_functionals (T : ℝ) (x : Fin n → X) :
    ∃ ℓ : Fin n → StrongDual ℝ X, (∀ s, ‖ℓ s‖ ≤ 1) ∧
      ∑ s, ℓ s (∑ h, degreeKernel T s h • x h) = degreeSupport T x := by
  choose ℓ hnorm heval using fun s => exists_dual_vector'' ℝ (∑ h, degreeKernel T s h • x h)
  exact ⟨ℓ, hnorm, Finset.sum_congr rfl fun s _ => heval s⟩

/-- The polar condition for an arbitrary collection of site maps is exactly membership
in the image of the product of their dual unit balls. -/
theorem dominated_iff_site_functionals {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : Fin n → U →ₗ[ℝ] X) (ξ : Module.Dual ℝ U) :
    (∀ x, |ξ x| ≤ ∑ s, ‖B s x‖) ↔
      ∃ ℓ : Fin n → Module.Dual ℝ X, (∀ s v, |ℓ s v| ≤ ‖v‖) ∧
        ∀ x, ξ x = ∑ s, ℓ s (B s x) := by
  classical
  constructor
  · intro h
    let b := LinearMap.pi B
    let P : Seminorm ℝ (Fin n → X) := ∑ s, (normSeminorm ℝ X).comp (LinearMap.proj s)
    have hP (v : Fin n → X) : P v = ∑ s, ‖v s‖ := by simp [P]
    have hk : LinearMap.ker b ≤ LinearMap.ker ξ := by
      intro x hx
      have hb := LinearMap.mem_ker.mp hx
      have hzero (s : Fin n) : B s x = 0 := congrFun hb s
      exact LinearMap.mem_ker.mpr (abs_nonpos_iff.mp (by simpa [hzero] using h x))
    let f := ((LinearMap.ker b).liftQ ξ hk).comp b.quotKerEquivRange.symm.toLinearMap
    have hf (x : U) : f (b.rangeRestrict x) = ξ x := by
      change (b.ker.liftQ ξ hk) (b.quotKerEquivRange.symm ⟨b x, _⟩) = ξ x
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    have hdom (y : LinearMap.range b) : f y ≤ P (y : Fin n → X) := by
      obtain ⟨x, hx⟩ := y.property
      have he : b.rangeRestrict x = y := Subtype.ext hx
      rw [← he, hf, hP]
      exact (le_abs_self _).trans (h x)
    obtain ⟨F, hext, hF⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ f hdom
    let ℓ (s : Fin n) := F.comp (LinearMap.single ℝ (fun _ : Fin n => X) s)
    refine ⟨ℓ, ?_, ?_⟩
    · intro s v
      simpa [ℓ, hP, Pi.single_apply, apply_ite norm] using hF (Pi.single s v)
    · intro x
      calc
        ξ x = F (b x) := (hext (b.rangeRestrict x) |>.trans (hf x)).symm
        _ = F (∑ s, Pi.single s (b x s)) := congrArg F (LinearMap.sum_single_apply _ (b x)).symm
        _ = ∑ s, ℓ s (B s x) := by rw [map_sum]; rfl
  · rintro ⟨ℓ, hnorm, heval⟩ x
    rw [heval]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hnorm s _)

theorem convex_supportBody (T : ℝ) : Convex ℝ (supportBody (n := n) (X := X) T) := by
  intro ξ hξ ζ hζ a b ha hb hab x
  calc
    |(a • ξ + b • ζ) x| = |a * ξ x + b * ζ x| := rfl
    _ ≤ |a * ξ x| + |b * ζ x| := abs_add_le _ _
    _ = a * |ξ x| + b * |ζ x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * degreeSupport T x + b * degreeSupport T x :=
      add_le_add (mul_le_mul_of_nonneg_left (hξ x) ha) (mul_le_mul_of_nonneg_left (hζ x) hb)
    _ = degreeSupport T x := by rw [← add_mul, hab, one_mul]

/-- Blockwise multiplication as a linear map on the primal directions. -/
def degreeContraction (c : Fin n → ℝ) : (Fin n → X) →ₗ[ℝ] (Fin n → X) where
  toFun x h := c h • x h
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' r x := funext fun h => smul_comm (c h) r (x h)

/-- The dual body is invariant up to the prescribed factor under simultaneous
independent contractions, including projections onto arbitrary collections of degrees. -/
theorem exists_contract_supportBody (n : ℕ) {η : ℝ} (hη : 1 < η) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (c : Fin n → ℝ), (∀ h, |c h| ≤ 1) →
      ∀ ξ ∈ supportBody (X := X) T, ∃ ζ ∈ supportBody T,
        ξ.comp (degreeContraction c) = η • ζ := by
  obtain ⟨T, hT, h⟩ := exists_degreeSupport_contract (X := X) n hη
  have hpos : 0 < η := by linarith
  refine ⟨T, hT, fun c hc ξ hξ => ⟨η⁻¹ • ξ.comp (degreeContraction c), ?_, ?_⟩⟩
  · intro x
    change |η⁻¹ * ξ (fun i => c i • x i)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
    exact (hξ _).trans (h c hc x)
  · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end Marcinkiewicz.FiniteCutoff
