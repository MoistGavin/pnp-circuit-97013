import Circuit97013ExactShapes
import Circuit97013ExactPart09

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match9 : sourceRows 2 0 = part9 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
