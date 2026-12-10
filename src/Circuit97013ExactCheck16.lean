import Circuit97013ExactShapes
import Circuit97013ExactPart16

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match16 : gateRows 0 = part16 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
