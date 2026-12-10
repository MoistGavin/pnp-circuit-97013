import Circuit97013PackedBase
import Circuit97013ExactPacks

namespace VerifyCircuit97013Cofactor8Replay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem exact_packing : Fparts = F := by
  rfl

#print axioms exact_packing

end VerifyCircuit97013Cofactor8Replay
