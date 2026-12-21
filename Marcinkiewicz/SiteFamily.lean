module

public import Marcinkiewicz.SiteSupport
public import Mathlib.Algebra.Lie.OfAssociative

/-! # Independent tensor sites with different generator scales -/

@[expose] public section

namespace Marcinkiewicz.FiniteCutoff

open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing

variable {ι d : Type*} [Fintype d] [DecidableEq d]

/-- Pointwise evaluation of a matrix-valued family is a Lie homomorphism. -/
noncomputable def siteProjection (j : ι) : (ι → Matrix d d ℂ) →ₗ⁅ℂ⁆ Matrix d d ℂ where
  toLinearMap := LinearMap.proj j
  map_lie' := rfl

/-- Add independently prescribed matrix representations on the sites of a finite tensor power. -/
noncomputable def independentSites (d : Type*) [Fintype d] [DecidableEq d] :
    (l : List ι) → (ι → Matrix d d ℂ) →ₗ⁅ℂ⁆ Matrix (Sites d l.length) (Sites d l.length) ℂ
  | [] => 0
  | j :: l => tensorSumLie.comp ((independentSites d l).prod (siteProjection j))

theorem independentSites_cons (j : ι) (l : List ι) (X : ι → Matrix d d ℂ) :
    independentSites d (j::l) X = siteSum (independentSites d l X) (X j) := rfl

theorem independentSites_hermitian (l : List ι) (X : ι → Matrix d d ℂ) (hx : ∀ i, (X i).IsHermitian) :
    (independentSites d l X).IsHermitian := by
  induction l with
  | nil => exact Matrix.isHermitian_zero
  | cons j l ih => exact siteSum_hermitian ih (hx j)

theorem independentSites_skew_transpose (l : List ι) (X : ι → Matrix d d ℂ)
    (hx : ∀ i, (X i).transpose = -X i) :
    (independentSites d l X).transpose = -independentSites d l X := by
  induction l with
  | nil => simp [independentSites]
  | cons j l ih => exact siteSum_skew_transpose ih (hx j)

/-- The norm of the sum is exactly additive for skew-transpose Hermitian families. -/
theorem norm_independentSites [Nonempty d] (l : List ι) (X : ι → Matrix d d ℂ)
    (hh : ∀ i, (X i).IsHermitian) (ht : ∀ i, (X i).transpose = -X i) :
    ‖independentSites d l X‖ = (l.map fun i => ‖X i‖).sum := by
  induction l with
  | nil => simp [independentSites]
  | cons j l ih =>
    have h := norm_siteSum_eq (independentSites_hermitian l X hh) (hh j)
      (independentSites_skew_transpose l X ht) (ht j)
    exact h.trans (by rw [ih]; simp [add_comm])

end Marcinkiewicz.FiniteCutoff
