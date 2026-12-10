import FifthSouthJ7

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000

theorem southResidual75 {t : ℕ} (big : 38≤t) : Goal109 t ⟨1,7,(2,0),(-2,-1)⟩ :=
  fifthNode_50 big

#print axioms southResidual75
end OMA.S_oeis_a225551.FifthRecovery
