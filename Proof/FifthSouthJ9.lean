import FifthSouthJ10
import FifthSouthSeeds

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
theorem fifthNode_36 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-4,-3)⟩ :=
  oneStep109 (by omega) (u:=none) (F:=[(-3,-3),(-5,-3),(-4,-2),(-4,-4),(-3,-2),(-3,-4),(-5,-2),(-5,-4)]) (by decide) ⟨fifthNode_34 big,fifthNode_29 big,fifthNode_32 big,fifthNode_31 big,fifthNode_35 big,fifthNode_33 big,fifthNode_30 big,fifthNode_28 big,True.intro⟩

theorem fifthNode_37 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-4,-2)⟩ :=
  oneStep109 (by omega) (u:=some (-3,0)) (F:=[(-4,-3),(-5,-1),(-5,-3)]) (by decide) ⟨fifthNode_24 big,fifthNode_23 big,fifthNode_22 big,True.intro⟩

theorem fifthNode_38 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-4,-1)⟩ :=
  oneStep109 (by omega) (u:=some (-2,0)) (F:=[(-5,-1),(-3,-2),(-5,-2)]) (by decide) ⟨fifthNode_26 big,fifthNode_27 big,fifthNode_25 big,True.intro⟩

theorem fifthNode_39 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-3,-3)⟩ :=
  loosenGoal (by decide) (routeNode109_465 (by omega : 16≤t))

theorem fifthNode_40 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-3,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_466 (by omega : 16≤t))

theorem fifthNode_41 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-3,-1)⟩ :=
  loosenGoal (by decide) (routeNode109_467 (by omega : 16≤t))

theorem fifthNode_42 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-2,-3)⟩ :=
  loosenGoal (by decide) (routeNode109_469 (by omega : 16≤t))

theorem fifthNode_43 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-2,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_470 (by omega : 16≤t))

theorem fifthNode_44 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,9,(2,0),(-2,-1)⟩ :=
  loosenGoal (by decide) (routeNode109_471 (by omega : 16≤t))

#print axioms fifthNode_44
end OMA.S_oeis_a225551.FifthRecovery
