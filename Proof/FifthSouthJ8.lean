import FifthSouthJ9
import FifthSouthSeeds

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
theorem fifthNode_45 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,8,(2,0),(-3,-2)⟩ :=
  oneStep109 (by omega) (u:=none) (F:=[(-2,-2),(-4,-2),(-3,-1),(-3,-3),(-2,-1),(-2,-3),(-4,-1),(-4,-3)]) (by decide) ⟨fifthNode_43 big,fifthNode_37 big,fifthNode_41 big,fifthNode_39 big,fifthNode_44 big,fifthNode_42 big,fifthNode_38 big,fifthNode_36 big,True.intro⟩

theorem fifthNode_46 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,8,(2,0),(-3,-1)⟩ :=
  oneStep109 (by omega) (u:=none) (F:=[(-2,-1),(-4,-1),(-3,-2),(-2,-2),(-4,-2)]) (by decide) ⟨fifthNode_44 big,fifthNode_38 big,fifthNode_40 big,fifthNode_43 big,fifthNode_37 big,True.intro⟩

theorem fifthNode_47 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,8,(2,0),(-2,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_494 (by omega : 16≤t))

theorem fifthNode_48 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,8,(2,0),(-1,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_497 (by omega : 16≤t))

theorem fifthNode_49 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,8,(2,0),(-1,-1)⟩ :=
  loosenGoal (by decide) (routeNode109_498 (by omega : 16≤t))

#print axioms fifthNode_49
end OMA.S_oeis_a225551.FifthRecovery
