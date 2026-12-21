module

public import Marcinkiewicz.GradedSites
public import Marcinkiewicz.SeparatingTuple
public import Marcinkiewicz.DegreeExclusion
public import Marcinkiewicz.TensorEvaluationScaling
public import Marcinkiewicz.BodyInterior

/-! # A single generator tuple with a full-dimensional, degree-contracting state body -/

public section

namespace Marcinkiewicz.FiniteCutoff

open scoped Matrix.Norms.L2Operator Topology
open Matrix Set

attribute [local instance] LieRing.ofAssociativeRing

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Nonempty d] {n : ℕ}

private theorem gradedSites_contractions {B : ℕ} (hB : 1 < B)
    {η : ℝ} (hη : 1 < η) (herr : 1 + n * Real.exp (-(Real.log B)) ≤ η * (1 - n * Real.exp (-(Real.log B))))
    (j : ι → Fin n) (H : ι → Matrix d d ℂ)
    (hh : ∀ i, (H i).IsHermitian) (ht : ∀ i, (H i).transpose = -H i) :
    DegreeContractions (fun i => (j i).val) (stateCoords (gradedSites B j H) '' densityMatrices _) η := by
  intro c hc y hy
  let G := gradedSites B j H
  let C (s : Fin n) := min 1 (max 0 (c s.val))
  have hC (s : Fin n) : |C s| ≤ 1 := by
    exact (abs_of_nonneg (le_min zero_le_one (le_max_left _ _))).trans_le (min_le_left _ _)
  have he (i : ι) : C (j i) = c (j i).val := by simp [C, max_eq_right (hc i).1, min_eq_right (hc i).2]
  have hη0 : 0 < η := zero_lt_one.trans hη
  refine ⟨fun i => (c (j i).val * y i) / η, ?_, fun i => by field_simp⟩
  have hchar := mem_stateCoords_image_iff_norm G (gradedSites_hermitian B j H hh) (gradedSites_skew_transpose B j H ht)
  apply (hchar _).mpr
  intro a
  have h := (hchar _).mp hy (fun i => C (j i) * a i)
  have hb := h.trans (norm_gradedSites_contract hB hη0.le herr j H hh ht a C hC)
  simp_rw [he] at hb
  simp only [← mul_div_assoc, ← Finset.sum_div, abs_div, abs_of_pos hη0]
  apply (div_le_iff₀ hη0).mpr
  simpa only [mul_comm η _, ← mul_assoc, mul_comm (c _) (a _)] using hb

private theorem gradedSites_interior {B : ℕ} (hB : 1 < B) (hn : 0 < n)
    (j : ι → Fin n) (H : ι → Matrix d d ℂ) (hi : LinearIndependent ℝ H)
    (hh : ∀ i, (H i).IsHermitian) (ht : ∀ i, (H i).transpose = -H i) :
    stateCoords (gradedSites B j H) '' densityMatrices _ ∈ 𝓝 0 := by
  apply Filter.mem_of_superset (stateCoords_image_mem_nhds_zero H hi hh ht)
  intro x hx
  apply (mem_stateCoords_image_iff_norm _ (gradedSites_hermitian B j H hh) (gradedSites_skew_transpose B j H ht) x).mpr
  intro a
  exact ((mem_stateCoords_image_iff_norm H hh ht x).mp hx a).trans (norm_le_gradedSites hB hn j H hh ht a)

omit [Fintype ι] [Nonempty d] in
private theorem independentSites_skew_adjoint (l : List ι) (Y : ι → Matrix d d ℂ)
    (hY : ∀ i, (Y i).conjTranspose = -Y i) :
    (independentSites d l Y).conjTranspose = -independentSites d l Y := by
  induction l with
  | nil => simp [independentSites]
  | cons i l ih =>
    rw [independentSites_cons]
    change (amplifyLeft _ _ _ + amplifyRight _ _ _).conjTranspose = -(_ + _)
    rw [Matrix.conjTranspose_add, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
    change star (independentSites d l Y) = -_ at ih
    change ∀ i, star (Y i) = -_ at hY
    rw [← map_star (amplifyLeft _ _) _, ← map_star (amplifyRight _ _) _, ih, hY, map_neg, map_neg, neg_add]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every independent homogeneous Lie family admits a single skew generator
tuple whose joint state body contains a neighbourhood of zero and tolerates
all coordinate contractions that are constant on each tensor degree. -/
theorem exists_degree_contracting_tuple [FiniteDimensional ℝ V]
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (hi : LinearIndependent ℝ H) (w : ι → ℕ)
    (hw : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i)
    {η : ℝ} (hη : 1 < η) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (_ : Nonempty d)
      (N : V →ₗ[ℝ] Matrix d d ℂ), (∀ v, (N v).conjTranspose = -N v) ∧
      (∀ v, (N v).transpose = -N v) ∧
      let Y := fun i => (-Complex.I) • TensorAlgebra.lift ℝ N (H i)
      let K := stateCoords Y '' densityMatrices d
      (∀ i, (Y i).IsHermitian) ∧ (∀ i, (Y i).transpose = -Y i) ∧ K ∈ 𝓝 0 ∧ DegreeContractions w K η := by
  classical
  obtain ⟨k, hk, N₀, hN₀, ht₀, hi₀, hh₀⟩ := exists_separating_pure_imaginary_tuple H hi
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let n := Finset.univ.sup w + 1
  let j (i : ι) : Fin n := ⟨w i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  obtain ⟨B, hB, herr⟩ := exists_integer_contraction_base n hη
  let l := scaleSchedule B n
  let ρ (s : Fin n) := (B:ℝ)^(2*s.val)
  let F := independentSites (Fin k) l
  let U := LinearMap.pi (fun s => ρ s • N₀)
  let N := (F.toLinearMap.restrictScalars ℝ).comp U
  let X := fun i => (-Complex.I) • TensorAlgebra.lift ℝ N₀ (H i)
  have hU (s : Fin n) (t : TensorAlgebra ℝ V) : TensorAlgebra.lift ℝ U t s =
      TensorAlgebra.lift ℝ (ρ s • N₀) t := by
    let P := Pi.evalAlgHom ℝ (fun _ : Fin n => Matrix (Fin k) (Fin k) ℂ) s
    have h : P.comp (TensorAlgebra.lift ℝ U) = TensorAlgebra.lift ℝ (ρ s • N₀) :=
      TensorAlgebra.hom_ext (by ext v; simp [P, U])
    exact DFunLike.congr_fun h t
  have he (i : ι) : (-Complex.I) • TensorAlgebra.lift ℝ N (H i) = gradedSites B j X i := by
    rw [show TensorAlgebra.lift ℝ N (H i) = F (TensorAlgebra.lift ℝ U (H i)) from
      lift_comp_lieHom_of_mem_lieSpan U F (H i).property]
    change (-Complex.I) • F _ = F _
    rw [← map_smul]
    apply congrArg F
    funext s
    simp only [Pi.smul_apply, hU, lift_smul_of_mem_generator_pow N₀ (ρ s) (hw i)]
    exact smul_comm _ _ _
  refine ⟨Sites (Fin k) l.length, inferInstance, inferInstance, inferInstance, N, ?_, ?_, ?_⟩
  · intro v
    exact independentSites_skew_adjoint l _ fun s => by
      change ((ρ s) • N₀ v).conjTranspose = -_
      simp [Matrix.conjTranspose_smul, hN₀, U]
  · intro v
    exact independentSites_skew_transpose l _ fun s => by
      change ((ρ s) • N₀ v).transpose = -_
      simp [Matrix.transpose_smul, ht₀, U]
  · dsimp only
    simp_rw [he]
    exact ⟨gradedSites_hermitian B j X (fun i => (hh₀ i).1),
      gradedSites_skew_transpose B j X (fun i => (hh₀ i).2),
      gradedSites_interior hB (Nat.zero_lt_succ _) j X hi₀ (fun i => (hh₀ i).1) (fun i => (hh₀ i).2),
      gradedSites_contractions hB hη herr j X (fun i => (hh₀ i).1) (fun i => (hh₀ i).2)⟩

/-- Lemma 10 (contraction by tensor degree). The same real skew evaluation
has all the separation properties of Lemma 9 for every contraction at once. -/
theorem exists_degree_contracting_real_tuple [FiniteDimensional ℝ V]
    (H : ι → LieSubalgebra.lieSpan ℝ (TensorAlgebra ℝ V) (Set.range (TensorAlgebra.ι ℝ)))
    (hi : LinearIndependent ℝ H) (w : ι → ℕ)
    (hw : ∀ i, (H i : TensorAlgebra ℝ V) ∈ (TensorAlgebra.ι ℝ).range ^ w i)
    {η : ℝ} (hη : 1 < η) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (_ : Nonempty d)
      (F : V →ₗ[ℝ] Matrix d d ℝ), (∀ v, (F v).transpose = -F v) ∧
      let G := Complex.ofRealAm.mapMatrix.comp (TensorAlgebra.lift ℝ F)
      let Y := fun i => (-Complex.I) • G (H i)
      let K := stateCoords Y '' densityMatrices d
      (∀ i, (Y i).IsHermitian) ∧ LinearIndependent ℝ Y ∧
      (∀ x ∈ K, -x ∈ K) ∧ K ∈ 𝓝 0 ∧ DegreeContractions w K η := by
  obtain ⟨d, fd, dd, nd, N, hs, ht, hh, hy, h0, hc⟩ := exists_degree_contracting_tuple H hi w hw hη
  obtain ⟨F, hf, he⟩ := exists_real_skew_evaluation N hs ht
  refine ⟨d, fd, dd, nd, F, hf, ?_⟩
  rw [he]
  obtain ⟨hsymm, hlin⟩ := symmetric_independent_of_interior _ hh hy h0
  exact ⟨hh, hlin, hsymm, h0, hc⟩

end Marcinkiewicz.FiniteCutoff
