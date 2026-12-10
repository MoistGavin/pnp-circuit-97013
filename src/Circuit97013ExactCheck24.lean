import Circuit97013ExactShapes
import Circuit97013ExactPart24

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match24 : fOutEq 5 7 (rowFun 5 cofactorTarget) cofactorRows = part24 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
