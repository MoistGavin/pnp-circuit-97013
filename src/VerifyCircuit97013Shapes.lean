import PEqualNP.Defs.MetaComplexity

set_option autoImplicit false

namespace VerifyCircuit97013Shapes

private def merge (orGate x y : Bool) : Bool :=
  if orGate then x || y else x && y

private def anchored (outerOr anchor left right : Bool) : Bool :=
  if outerOr then anchor && (left || right) else anchor || (left && right)

/-- Three pairs form a triangle on inputs 0, 1 and 2.
Inputs 3, 4 and 5 are the singleton anchors for the three pairs. -/
def triangle (firstOr finalOr : Bool) (x : Fin 6 → Bool) : Bool :=
  merge finalOr
    (merge firstOr (anchored firstOr (x 3) (x 0) (x 1))
      (anchored firstOr (x 4) (x 0) (x 2)))
    (anchored finalOr (x 5) (x 1) (x 2))

def weightTwoCount (f : (Fin 6 → Bool) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun ij => ij.1 < ij.2 ∧ f (fun i => decide (i = ij.1 ∨ i = ij.2)) = true)).card

theorem triangle_counts : ∀ firstOr finalOr : Bool,
    weightTwoCount (triangle firstOr finalOr) =
      if firstOr then (if finalOr then 6 else 0) else (if finalOr then 3 else 0) := by
  decide +kernel

theorem triangle_count_ne_five : ∀ firstOr finalOr : Bool,
    weightTwoCount (triangle firstOr finalOr) ≠ 5 := by
  decide +kernel

theorem sharedOrOr (a b h : Bool) :
    ((a || h) || (b || h)) = (h || (a || b)) := by
  revert a b h
  decide +kernel

theorem sharedOrAnd (a b h : Bool) :
    ((a || h) && (b || h)) = (h || (a && b)) := by
  revert a b h
  decide +kernel

theorem sharedAndOr (a b h : Bool) :
    ((a && h) || (b && h)) = (h && (a || b)) := by
  revert a b h
  decide +kernel

theorem sharedAndAnd (a b h : Bool) :
    ((a && h) && (b && h)) = (h && (a && b)) := by
  revert a b h
  decide +kernel

theorem sharedOrAndThenOr (a b h d : Bool) :
    (((a || h) && d) || (b || h)) = (h || (b || (a && d))) := by
  revert a b h d
  decide +kernel

theorem sharedOrOrThenAnd (a b h d : Bool) :
    (((a || h) || d) && (b || h)) = (h || ((a || d) && b)) := by
  revert a b h d
  decide +kernel

theorem sharedAndOrThenAnd (a b h d : Bool) :
    (((a && h) || d) && (b && h)) = (h && (b && (a || d))) := by
  revert a b h d
  decide +kernel

theorem sharedAndAndThenOr (a b h d : Bool) :
    (((a && h) && d) || (b && h)) = (h && ((a && d) || b)) := by
  revert a b h d
  decide +kernel

#print axioms triangle_count_ne_five
#print axioms sharedOrAndThenOr

end VerifyCircuit97013Shapes
