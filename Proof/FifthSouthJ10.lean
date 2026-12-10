import FifthSouthJ11
import FifthSouthSeeds

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
theorem fifthNode_22 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,10,(-3,0),(-5,-3)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_372 (by omega : 16≤t)))

theorem fifthNode_23 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,10,(-3,0),(-5,-1)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_377 (by omega : 16≤t)))

theorem fifthNode_24 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,10,(-3,0),(-4,-3)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_373 (by omega : 16≤t)))

theorem fifthNode_25 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,10,(-2,0),(-5,-2)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_380 (by omega : 16≤t)))

theorem fifthNode_26 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,10,(-2,0),(-5,-1)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_382 (by omega : 16≤t)))

theorem fifthNode_27 {t : ℕ} (big : 38≤t) : Goal109 t ⟨3,10,(-2,0),(-3,-2)⟩ :=
  loosenGoal (by decide) (swapGoal (routeNode109_381 (by omega : 16≤t)))

theorem fifthNode_28 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-5,-4)⟩ :=
  oneStep109 (by omega) (u:=some (-1,-3)) (F:=[(-4,-4),(-6,-4),(-5,-5),(-4,-5),(-6,-5)]) (by decide) ⟨fifthNode_21 big,fifthNode_18 big,fifthNode_19 big,fifthNode_20 big,fifthNode_17 big,True.intro⟩

theorem fifthNode_29 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-5,-3)⟩ :=
  oneStep109 (by omega) (u:=some (-2,0)) (F:=[(-4,-3),(-6,-3),(-5,-2),(-5,-4),(-4,-4),(-6,-2)]) (by decide) ⟨fifthNode_14 big,fifthNode_9 big,fifthNode_12 big,fifthNode_11 big,fifthNode_13 big,fifthNode_10 big,True.intro⟩

theorem fifthNode_30 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-5,-2)⟩ :=
  oneStep109 (by omega) (u:=some (-4,0)) (F:=[(-5,-3),(-6,-1),(-6,-3)]) (by decide) ⟨fifthNode_8 big,fifthNode_7 big,fifthNode_6 big,True.intro⟩

theorem fifthNode_31 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-4,-4)⟩ :=
  loosenGoal (by decide) (routeNode109_426 (by omega : 16≤t))

theorem fifthNode_32 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-4,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_428 (by omega : 16≤t))

theorem fifthNode_33 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-3,-4)⟩ :=
  loosenGoal (by decide) (routeNode109_429 (by omega : 16≤t))

theorem fifthNode_34 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-3,-3)⟩ :=
  oneStep109 (by omega) (u:=some (-2,0)) (F:=[(-4,-3),(-3,-2),(-3,-4),(-4,-4)]) (by decide) ⟨fifthNode_14 big,fifthNode_16 big,fifthNode_15 big,fifthNode_13 big,True.intro⟩

theorem fifthNode_35 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,10,(2,0),(-3,-2)⟩ :=
  loosenGoal (by decide) (routeNode109_430 (by omega : 16≤t))

#print axioms fifthNode_35
end OMA.S_oeis_a225551.FifthRecovery
