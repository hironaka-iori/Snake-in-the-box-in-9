import Std

namespace Snake322

def bitDistance (x y : Bool) : Nat := if x = y then 0 else 1

-- The two original bits belonging to projected bit f and sheet s are
-- xor f s and s. All other coordinates keep their original values.
def liftedDistance (d : Nat) (f g s t : Bool) : Nat :=
  d + bitDistance (xor f s) (xor g t) + bitDistance s t

def sheetCondition (d : Nat) (f g s t next : Bool) : Prop :=
  if next then (d = 0 ∧ f ≠ g) ∨ (d = 1 ∧ f = g ∧ s = t)
  else (d = 0 → f = g ∧ s ≠ t) ∧ (d = 1 → f ≠ g ∨ s ≠ t)

theorem pair_rule (d : Nat) (f g s t next : Bool) :
    (if next then liftedDistance d f g s t = 1
     else 2 ≤ liftedDistance d f g s t) ↔ sheetCondition d f g s t next := by
  cases f <;> cases g <;> cases s <;> cases t <;> cases next <;>
    simp [sheetCondition, liftedDistance, bitDistance, xor] <;> omega

-- ordinaryDistance is the Hamming distance on the unmerged coordinates.
-- The equivalence is pointwise, so any choice of this distance is allowed.
theorem induced_iff_sheet_conditions {N : Nat}
    (ordinaryDistance : Fin N → Fin N → Nat) (f s : Fin N → Bool) :
    (∀ i j : Fin N, i < j →
      if decide (i.val + 1 = j.val) then
        liftedDistance (ordinaryDistance i j) (f i) (f j) (s i) (s j) = 1
      else 2 ≤ liftedDistance (ordinaryDistance i j) (f i) (f j) (s i) (s j)) ↔
    (∀ i j : Fin N, i < j → sheetCondition (ordinaryDistance i j)
      (f i) (f j) (s i) (s j) (decide (i.val + 1 = j.val))) := by
  constructor
  · intro h i j hij
    exact (pair_rule _ _ _ _ _ _).mp (h i j hij)
  · intro h i j hij
    exact (pair_rule _ _ _ _ _ _).mpr (h i j hij)

end Snake322
