import Circuit97013ExactShapes
import Circuit97013ExactPart06

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match6 : sourceRows 1 4 = part6 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
