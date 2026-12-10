import Circuit97013ExactShapes
import Circuit97013ExactPart18

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match18 : gateRows 2 = part18 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
