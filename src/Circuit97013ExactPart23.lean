import PEqualNP.Library.LRAT.Checker

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def words23 : List Nat := [
6130387962369315195818485121773615970814416453093593410]

noncomputable def part23 : List (List Nat) := decodeF (unpack 13 words23)

end VerifyCircuit97013Cofactor8Replay
