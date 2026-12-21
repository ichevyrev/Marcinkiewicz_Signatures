module

public import Mathlib.Data.List.Basic

@[expose] public section

namespace Marcinkiewicz

/-- All order-preserving interleavings, once per assignment of letters to the two words. -/
def shuffles {ι : Type*} : List ι → List ι → List (List ι)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (shuffles u (b :: v)).map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·)
termination_by u v => u.length + v.length

end Marcinkiewicz
