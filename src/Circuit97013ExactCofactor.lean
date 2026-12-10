import Circuit97013ExactLift
import Circuit97013PackedSegment000
import Circuit97013PackedSegment001
import Circuit97013PackedSegment002
import Circuit97013PackedSegment003
import Circuit97013PackedSegment004
import Circuit97013PackedSegment005
import Circuit97013PackedSegment006
import Circuit97013PackedSegment007
import Circuit97013PackedSegment008
import Circuit97013PackedSegment009
import Circuit97013PackedSegment010
import Circuit97013PackedSegment011
import Circuit97013PackedSegment012
import Circuit97013PackedSegment013
import Circuit97013PackedSegment014
import Circuit97013PackedSegment015
import Circuit97013PackedSegment016
import Circuit97013PackedSegment017
import Circuit97013PackedSegment018
import Circuit97013PackedSegment019
import Circuit97013PackedSegment020
import Circuit97013PackedSegment021
import Circuit97013PackedSegment022
import Circuit97013PackedSegment023
import Circuit97013PackedSegment024
import Circuit97013PackedSegment025
import Circuit97013PackedSegment026
import Circuit97013PackedSegment027
import Circuit97013PackedSegment028
import Circuit97013PackedSegment029
import Circuit97013PackedSegment030
import Circuit97013PackedSegment031
import Circuit97013PackedSegment032
import Circuit97013PackedSegment033
import Circuit97013PackedSegment034
import Circuit97013PackedSegment035
import Circuit97013PackedSegment036
import Circuit97013PackedSegment037
import Circuit97013PackedSegment038
import Circuit97013PackedSegment039
import Circuit97013PackedSegment040
import Circuit97013PackedSegment041
import Circuit97013PackedSegment042
import Circuit97013PackedSegment043
import Circuit97013PackedSegment044
import Circuit97013PackedSegment045
import Circuit97013PackedSegment046
import Circuit97013PackedSegment047
import Circuit97013PackedSegment048
import Circuit97013PackedSegment049
import Circuit97013PackedSegment050
import Circuit97013PackedSegment051
import Circuit97013PackedSegment052
import Circuit97013PackedSegment053
import Circuit97013PackedSegment054
import Circuit97013PackedSegment055
import Circuit97013PackedSegment056
import Circuit97013PackedSegment057
import Circuit97013PackedSegment058
import Circuit97013PackedSegment059
import Circuit97013PackedSegment060
import Circuit97013PackedSegment061
import Circuit97013PackedSegment062
import Circuit97013PackedSegment063
import Circuit97013PackedSegment064
import Circuit97013PackedSegment065
import Circuit97013PackedSegment066
import Circuit97013PackedSegment067
import Circuit97013PackedSegment068
import Circuit97013PackedSegment069
import Circuit97013PackedSegment070
import Circuit97013PackedSegment071
import Circuit97013PackedSegment072
import Circuit97013PackedSegment073
import Circuit97013PackedSegment074
import Circuit97013PackedSegment075
import Circuit97013PackedSegment076
import Circuit97013PackedSegment077
import Circuit97013PackedSegment078
import Circuit97013PackedSegment079
import Circuit97013PackedSegment080
import Circuit97013PackedSegment081

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg81 a (seg80 a (seg79 a (seg78 a (seg77 a (seg76 a (seg75 a (seg74 a (seg73 a (seg72 a (seg71 a (seg70 a (seg69 a (seg68 a (seg67 a (seg66 a (seg65 a (seg64 a (seg63 a (seg62 a (seg61 a (seg60 a (seg59 a (seg58 a (seg57 a (seg56 a (seg55 a (seg54 a (seg53 a (seg52 a (seg51 a (seg50 a (seg49 a (seg48 a (seg47 a (seg46 a (seg45 a (seg44 a (seg43 a (seg42 a (seg41 a (seg40 a (seg39 a (seg38 a (seg37 a (seg36 a (seg35 a (seg34 a (seg33 a (seg32 a (seg31 a (seg30 a (seg29 a (seg28 a (seg27 a (seg26 a (seg25 a (seg24 a (seg23 a (seg22 a (seg21 a (seg20 a (seg19 a (seg18 a (seg17 a (seg16 a (seg15 a (seg14 a (seg13 a (seg12 a (seg11 a (seg10 a (seg9 a (seg8 a (seg7 a (seg6 a (seg5 a (seg4 a (seg3 a (seg2 a (seg1 a (seg0 a ha)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem lower : ∀ t : Nat, PEqualNP.MetaComplexity.HasCircuitSize 5 cofactorTarget t → 8 ≤ t :=
  lower_of_packed_unsat unsat

#print axioms lower

end VerifyCircuit97013Cofactor8Replay
