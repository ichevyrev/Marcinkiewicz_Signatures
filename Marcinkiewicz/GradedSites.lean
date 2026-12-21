module

public import Marcinkiewicz.SiteFamily
public import Marcinkiewicz.ScaleSchedule

/-! # The joint expectation body on a graded tensor-site schedule -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator Topology
open Matrix Set
attribute [local instance] LieRing.ofAssociativeRing

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] {n : ℕ}

noncomputable def gradedSites (B : ℕ) (j : ι → Fin n) (H : ι → Matrix d d ℂ) (i : ι) :=
  independentSites d (scaleSchedule B n) (fun s => ((B:ℝ)^(2*s.val))^(j i).val • H i)

private def degreeBlock {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ι → Fin n) (H : ι → E) (a : ι → ℝ) (h : Fin n) :=
  ∑ i, if j i = h then a i • H i else 0

private theorem sum_degreeBlock {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ι → Fin n) (H : ι → E) (a : ι → ℝ) (t : ℝ) :
    ∑ h : Fin n, t^h.val • degreeBlock j H a h = ∑ i, a i • (t^(j i).val • H i) := by
  simp only [degreeBlock, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_comm (a i)]

private theorem degreeBlock_rescale {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ι → Fin n) (H : ι → E) (a : ι → ℝ) (c : Fin n → ℝ) (h : Fin n) :
    degreeBlock j H (fun i => c (j i) * a i) h = c h • degreeBlock j H a h := by
  simp only [degreeBlock, Finset.smul_sum, smul_ite, smul_zero]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with he
  · rw [he, smul_smul]
  · rfl

omit [Fintype ι] in
theorem gradedSites_hermitian (B : ℕ) (j : ι → Fin n) (H : ι → Matrix d d ℂ)
    (hh : ∀ i, (H i).IsHermitian) (i : ι) : (gradedSites B j H i).IsHermitian :=
  independentSites_hermitian _ _ (fun _ => (hh i).smul (IsSelfAdjoint.all _))

omit [Fintype ι] in
theorem gradedSites_skew_transpose (B : ℕ) (j : ι → Fin n) (H : ι → Matrix d d ℂ)
    (ht : ∀ i, (H i).transpose = -H i) (i : ι) : (gradedSites B j H i).transpose = -gradedSites B j H i :=
  independentSites_skew_transpose _ _ (fun s => by simp [Matrix.transpose_smul, ht])

private theorem norm_gradedSites [Nonempty d] (B : ℕ) (j : ι → Fin n) (H : ι → Matrix d d ℂ)
    (hh : ∀ i, (H i).IsHermitian) (ht : ∀ i, (H i).transpose = -H i) (a : ι → ℝ) :
    ‖∑ i, a i • gradedSites B j H i‖ =
      ((scaleSchedule B n).map fun s => ‖∑ i, a i • (((B:ℝ)^(2*s.val))^(j i).val • H i)‖).sum := by
  let L := (independentSites d (scaleSchedule B n)).toLinearMap.restrictScalars ℝ
  let Z (i : ι) (s : Fin n) := ((B:ℝ)^(2*s.val))^(j i).val • H i
  change ‖∑ i, a i • L (Z i)‖ = _
  simp only [← map_smul, ← map_sum]
  have hh' (s : Fin n) : ((∑ i, a i • Z i) s).IsHermitian := by
    change ((∑ i, a i • Z i) s).conjTranspose = _
    simp only [Finset.sum_apply, Pi.smul_apply, Z, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial]
    exact Finset.sum_congr rfl fun i _ => by rw [show (H i).conjTranspose = H i from hh i]
  have ht' (s : Fin n) : ((∑ i, a i • Z i) s).transpose = -((∑ i, a i • Z i) s) := by
    simp [Finset.sum_apply, Matrix.transpose_sum, Matrix.transpose_smul, Z, ht, Finset.sum_neg_distrib]
  exact (norm_independentSites (d := d) _ (∑ i, a i • Z i) hh' ht').trans (by simp [Z, Finset.sum_apply])

theorem norm_gradedSites_contract [Nonempty d] {B : ℕ} (hB : 1 < B)
    {η : ℝ} (hη : 0 ≤ η) (herr : 1 + n * Real.exp (-(Real.log B)) ≤ η * (1 - n * Real.exp (-(Real.log B))))
    (j : ι → Fin n) (H : ι → Matrix d d ℂ)
    (hh : ∀ i, (H i).IsHermitian) (ht : ∀ i, (H i).transpose = -H i)
    (a : ι → ℝ) (c : Fin n → ℝ) (hc : ∀ h, |c h| ≤ 1) :
    ‖∑ i, (c (j i) * a i) • gradedSites B j H i‖ ≤ η * ‖∑ i, a i • gradedSites B j H i‖ := by
  simp only [norm_gradedSites B j H hh ht, ← sum_degreeBlock, scaleSchedule_norm_sum (by omega : 0 < B),
    degreeBlock_rescale]
  have h := degreeSupport_contract (Real.log_nonneg (by exact_mod_cast hB.le)) hη herr c hc
    (fun h => (B:ℝ)^(h.val^2) • degreeBlock j H a h)
  simp_rw [smul_comm (c _) ((B:ℝ)^_)] at h
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem norm_le_gradedSites [Nonempty d] {B : ℕ} (hB : 1 < B) (hn : 0 < n)
    (j : ι → Fin n) (H : ι → Matrix d d ℂ)
    (hh : ∀ i, (H i).IsHermitian) (ht : ∀ i, (H i).transpose = -H i) (a : ι → ℝ) :
    ‖∑ i, a i • H i‖ ≤ ‖∑ i, a i • gradedSites B j H i‖ := by
  rw [norm_gradedSites B j H hh ht, sum_scaleSchedule]
  let s : Fin n := ⟨0, hn⟩
  have h := Finset.single_le_sum (f := fun s : Fin n => (siteCount B n s : ℝ) *
    ‖∑ i, a i • (((B:ℝ)^(2*s.val))^(j i).val • H i)‖) (fun s _ => by positivity) (Finset.mem_univ s)
  apply le_trans _ h
  simp only [s, mul_zero, pow_zero, one_pow, one_smul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact_mod_cast (Nat.one_le_pow _ _ (by omega : 0 < B))

end Marcinkiewicz.FiniteCutoff
