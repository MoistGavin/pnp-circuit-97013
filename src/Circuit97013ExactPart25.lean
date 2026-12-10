import PEqualNP.Library.LRAT.Checker

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def words25 : List Nat := [
549802561880]

noncomputable def part25 : List (List Nat) := decodeF (unpack 13 words25)

end VerifyCircuit97013Cofactor8Replay
