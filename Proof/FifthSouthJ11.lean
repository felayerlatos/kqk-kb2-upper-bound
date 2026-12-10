import FifthSouthJ12
import FifthSouthSeeds

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
theorem fifthNode_6 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-4,0),(-6,-3)⟩ :=
  loosenGoal (by decide) (routeNode109_12 (by omega : 16≤t))

theorem fifthNode_7 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-4,0),(-6,-1)⟩ :=
  loosenGoal (by decide) (routeNode109_13 (by omega : 16≤t))

theorem fifthNode_8 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-4,0),(-5,-3)⟩ :=
  loosenGoal (by decide) (routeNode109_14 (by omega : 16≤t))

theorem fifthNode_9 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-6,-3)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_254 (by omega : 16≤t)))

theorem fifthNode_10 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-6,-2)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_257 (by omega : 16≤t)))

theorem fifthNode_11 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-5,-4)⟩ :=
  loosenGoal (by decide) (routeNode109_186 (by omega : 16≤t))

theorem fifthNode_12 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-5,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_78 (by omega : 16≤t))

theorem fifthNode_13 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-4,-4)⟩ :=
  loosenGoal (by decide) (routeNode109_189 (by omega : 16≤t))

theorem fifthNode_14 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-4,-3)⟩ :=
  loosenGoal (by decide) (routeNode109_190 (by omega : 16≤t))

theorem fifthNode_15 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-3,-4)⟩ :=
  loosenGoal (by decide) (routeNode109_192 (by omega : 16≤t))

theorem fifthNode_16 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-2,0),(-3,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_80 (by omega : 16≤t))

theorem fifthNode_17 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-1,-3),(-6,-5)⟩ :=
  oneStep109 (by omega) (u:=some (-5,-3)) (F:=[(-6,-6),(-7,-4),(-7,-6)]) (by decide) ⟨fifthNode_2 big,fifthNode_1 big,fifthNode_0 big,True.intro⟩

theorem fifthNode_18 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-1,-3),(-6,-4)⟩ :=
  oneStep109 (by omega) (u:=some (-4,-3)) (F:=[(-7,-4),(-5,-5),(-7,-5)]) (by decide) ⟨fifthNode_4 big,fifthNode_5 big,fifthNode_3 big,True.intro⟩

theorem fifthNode_19 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-1,-3),(-5,-5)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_165 (by omega : 16≤t)))

theorem fifthNode_20 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-1,-3),(-4,-5)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_38 (by omega : 16≤t)))

theorem fifthNode_21 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,11,(-1,-3),(-4,-4)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_40 (by omega : 16≤t)))

#print axioms fifthNode_21
end OMA.S_oeis_a225551.FifthRecovery
