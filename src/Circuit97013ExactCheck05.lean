import Circuit97013ExactShapes
import Circuit97013ExactPart05

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match5 : sourceRows 1 3 = part5 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
