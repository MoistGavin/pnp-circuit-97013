import PEqualNP.Library.LRAT.Checker

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def words0 : List Nat := [
93036133151794046092718841085513443224145531487879180775491586139726781481032020483190543351955030063212542531217166750563813547399217154]

noncomputable def part0 : List (List Nat) := decodeF (unpack 13 words0)

end VerifyCircuit97013Cofactor8Replay
