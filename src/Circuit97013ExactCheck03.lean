import Circuit97013ExactShapes
import Circuit97013ExactPart03

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match3 : sourceRows 1 1 = part3 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
