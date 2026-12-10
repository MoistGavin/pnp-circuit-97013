import Circuit97013ExactShapes
import Circuit97013ExactPart12

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match12 : sourceRows 2 3 = part12 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
