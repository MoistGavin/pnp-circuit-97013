import PEqualNP.Defs.MetaComplexity

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013Upper17

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 7 → Bool) : Bool :=
  (27018376255036494321698597066071 : Nat).testBit (tableIndex x)

/-- Factor the four K4 stars in pairs, then add the obstruction at input zero. -/
def witness : Circuit := ⟨[
  ⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩,
  ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [6, 13]⟩,
  ⟨.or, [10, 14]⟩,
  ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [16, 17]⟩,
  ⟨.or, [19, 18]⟩, ⟨.and, [0, 20]⟩, ⟨.or, [15, 21]⟩, ⟨.not, [22]⟩], 23⟩

theorem upper : HasCircuitSize 7 target 17 :=
  ⟨witness,by simp [FanInTwo,witness],by decide +kernel,by decide +kernel⟩

theorem exact_witness_size : witness.size = 17 := by decide +kernel

#print axioms upper

end VerifyCircuit97013Upper17
