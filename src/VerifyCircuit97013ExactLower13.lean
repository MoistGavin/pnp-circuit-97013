import VerifyCircuit97013RawExclusion
import VerifyCircuit97013InternalOne
import VerifyCircuit97013InternalTwo
import VerifyCircuit97013Upper17

set_option autoImplicit false

namespace VerifyCircuit97013ExactLower13

open PEqualNP.MetaComplexity
open VerifyCircuit97013Conditional13 (falseCofactor target)
open VerifyCircuit97013Endpoint VerifyCircuit97013PositiveLayout
open VerifyCircuit97013InternalBudget VerifyCircuit97013InternalLossless

/-- The increasing six-input cofactor needs at least nine signed gates. -/
theorem positive_lower (s : Nat) (h : HasCircuitSize 6 positiveCofactor s) : 9 ≤ s := by
  by_contra small
  obtain ⟨C,fan,size,eval⟩ := h
  obtain ⟨D⟩ := shape_at_cap8 ⟨C,fan,by omega,eval⟩
  by_cases raw : D.extra < 6
  · exact VerifyCircuit97013RawExclusion.no_raw_extra D raw
  have internal : 6 ≤ D.extra := by omega
  rcases (internal_tight D internal).2.2 with one | two
  · exact VerifyCircuit97013InternalOne.no_one_inner D internal one
  · exact VerifyCircuit97013InternalTwo.no_two_inner D internal two

/-- The decreasing six-input cofactor needs at least ten signed gates. -/
theorem cofactor_lower (s : Nat) (h : HasCircuitSize 6 falseCofactor s) : 10 ≤ s := by
  by_contra small
  obtain ⟨C,fan,size,eval⟩ := h
  have positive : HasCircuitSize 6 positiveCofactor 8 :=
    cofactor_cap9_reduces ⟨C,fan,by omega,eval⟩
  exact (by decide : ¬ 9 ≤ 8) (positive_lower 8 positive)

/-- The seven-input table in L-meta-97013 needs at least thirteen signed gates. -/
theorem lower13 (s : Nat) (h : HasCircuitSize 7 target s) : 13 ≤ s :=
  VerifyCircuit97013Conditional13.lower13 cofactor_lower s h

/-- Both ends of the checked size interval use the same table and gate basis. -/
theorem bounds :
    (∀ s, HasCircuitSize 7 target s → 13 ≤ s) ∧ HasCircuitSize 7 target 17 :=
  ⟨lower13, VerifyCircuit97013Upper17.upper⟩

#print axioms positive_lower
#print axioms cofactor_lower
#print axioms lower13
#print axioms bounds

end VerifyCircuit97013ExactLower13
