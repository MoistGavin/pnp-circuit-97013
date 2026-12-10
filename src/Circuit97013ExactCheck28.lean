import Circuit97013ExactShapes
import Circuit97013ExactPart28

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match28 : fPadRd 5 7 = part28 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
