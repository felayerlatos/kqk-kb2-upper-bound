import FifthSouthJ8
import FifthSouthSeeds

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
theorem fifthNode_50 {t : ℕ} (big : 38≤t) : Goal109 t ⟨1,7,(2,0),(-2,-1)⟩ :=
  oneStep109 (by omega) (u:=none) (F:=[(-1,-1),(-3,-1),(-2,-2),(-1,-2),(-3,-2)]) (by decide) ⟨fifthNode_49 big,fifthNode_46 big,fifthNode_47 big,fifthNode_48 big,fifthNode_45 big,True.intro⟩

#print axioms fifthNode_50
end OMA.S_oeis_a225551.FifthRecovery
