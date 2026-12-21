module

public import Marcinkiewicz.Shuffles
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Marcinkiewicz

/-- The unit and coproduct conditions on the full word series. -/
def IsGrouplike {ι : Type*} (x : List ι → ℝ) : Prop :=
  x [] = 1 ∧ ∀ u v, x u * x v = ((shuffles u v).map x).sum

end Marcinkiewicz
