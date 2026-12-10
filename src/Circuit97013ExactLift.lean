import Circuit97013ExactBridge
import Circuit97013ExactPacking

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option autoImplicit false

theorem lower_of_packed_unsat (hu : ¬ FormulaSat F) (t : Nat) :
    PEqualNP.MetaComplexity.HasCircuitSize 5 cofactorTarget t → 8 ≤ t :=
  size_of_unsat2 5 7 cofactorTarget cofactorRows (by decide)
    (fun h => hu ((exact_formula.trans exact_packing) ▸ h)) t

#print axioms lower_of_packed_unsat

end VerifyCircuit97013Cofactor8Replay
