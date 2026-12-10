import PEqualNP.Library.LRAT.Checker

namespace VerifyCircuit97013Cofactor8Replay

open PEqualNP.Library.LRAT

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def words27 : List Nat := [
27609295139395816425797345807003195507600888909787387348772858521474175]

noncomputable def part27 : List (List Nat) := decodeF (unpack 13 words27)

end VerifyCircuit97013Cofactor8Replay
