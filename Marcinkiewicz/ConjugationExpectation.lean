module

public import Marcinkiewicz.ExpectedEvaluation
public import Marcinkiewicz.GrouplikeEvaluation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The expected conjugation action

The second identity in the manuscript's matrix integrability lemma is obtained
by evaluating the random series in the Banach algebra of continuous complex
endomorphisms of the matrix space. For each fixed T, the grouplike coproduct
identifies this evaluation with conjugation by the evaluated random matrix.
-/

public section

namespace Marcinkiewicz

attribute [local instance] LieRing.ofAssociativeRing

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {V ι Ω d : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype d] [DecidableEq d]

/-- Expected conjugation by the matrix-valued random evaluation, at any fixed
matrix T, is the exponential of the represented polynomial applied to T. -/
theorem integral_conjugation_eq_exp [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : Module.Basis ι ℝ V) (A : TensorAlgebra ℝ V) (X : Ω → List ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, IsGrouplike (X ω)) (hi : ∀ w, Integrable (fun ω => X ω w) μ)
    (he : ∀ w : List ι, HasSum
      (fun n : ℕ => b.tensorAlgebra.repr (A ^ n) (FreeMonoid.ofList w) / n.factorial)
      (∫ ω, X ω w ∂μ)) (N : V →ₗ[ℝ] Matrix d d ℂ) (T : Matrix d d ℂ) :
    let Y := fun ω => ∑' w : List ι, X ω w • (w.map (fun i => N (b i))).prod
    Integrable (fun ω => Y ω * T * (Y ω).conjTranspose) μ ∧
      (∫ ω, Y ω * T * (Y ω).conjTranspose ∂μ) =
        (NormedSpace.exp (LinearMap.toContinuousLinearMap (tensorMatrixAction N A))) T := by
  classical
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let M := Matrix d d ℂ
  let e : (M →ₗ[ℂ] M) ≃ₐ[ℝ] (M →L[ℂ] M) :=
    (Module.End.toContinuousLinearMap (𝕜 := ℂ) M).restrictScalars ℝ
  let P := e.toLinearMap.comp (matrixAction.toLinearMap.comp N)
  let a := fun i => N (b i)
  let z := fun i => P (b i)
  let Y := fun ω => ∑' w : List ι, X ω w • (w.map a).prod
  let Z := fun ω => ∑' w : List ι, X ω w • (w.map z).prod
  let r := 1 + ∑ i, ‖a i‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have ha (i : ι) : ‖a i‖ ≤ r :=
    (Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [r]; linarith)
  have hrad : 0 < 2 * r := by positivity
  have hweights := (weighted_levelNorm_of_expected_exp b A hg hi he hrad).1
  obtain ⟨hab, hZ, _⟩ := random_word_evaluation b A X hg hi he z
  have hZi : Integrable Z μ := hZ.integrable (by norm_num)
  have hword (w : List ι) : (w.map z).prod = e ((w.map fun i => matrixAction (a i)).prod) := by
    rw [map_list_prod, List.map_map]
    rfl
  have happ : (fun ω => Z ω T) =ᵐ[μ] (fun ω => Y ω * T * (Y ω).conjTranspose) := by
    filter_upwards [hweights, hg, hab] with ω hw hgroup hseries
    have hdet := hasSum_matrixAction_of_grouplike (X ω) hgroup a T hr.le ha
      (hasSum_weighted_words _ hrad.le hw).summable
    have hZsum : HasSum (fun w : List ι => X ω w • (w.map z).prod) (Z ω) :=
      hseries.of_norm.hasSum
    have hAt := (ContinuousLinearMap.apply ℂ M T).hasSum hZsum
    apply HasSum.unique _ hdet
    convert! hAt using 1
    funext w
    rw [hword]
    rfl
  have hLift : TensorAlgebra.lift ℝ P = e.toAlgHom.comp (tensorMatrixAction N) := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [tensorMatrixAction, P]
  have hExpect := integral_word_evaluation_eq_exp (B := M →L[ℂ] M) (μ := μ) b A X hg hi he P
  change Integrable (fun ω => Y ω * T * (Y ω).conjTranspose) μ ∧ _
  constructor
  · have hApplied : Integrable (fun ω => Z ω T) μ := by
      exact (ContinuousLinearMap.apply ℂ M T).integrable_comp (φ := Z) hZi
    exact hApplied.congr happ
  · calc
      _ = ∫ ω, Z ω T ∂μ := integral_congr_ae happ.symm
      _ = (∫ ω, Z ω ∂μ) T := (ContinuousLinearMap.integral_apply (φ := Z) hZi T).symm
      _ = (NormedSpace.exp (TensorAlgebra.lift ℝ P A)) T :=
        congrArg (fun L : M →L[ℂ] M => L T) hExpect
      _ = _ := by rw [hLift]; rfl

end Marcinkiewicz
