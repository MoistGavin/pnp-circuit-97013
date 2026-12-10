import Circuit97013ExactShapes
import Circuit97013ExactPart38

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem match38 : lexRows 5 = part38 := by decide +kernel

end VerifyCircuit97013Cofactor8Replay
