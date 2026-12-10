import FifthSouthSeeds

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
theorem fifthNode_0 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,12,(-5,-3),(-7,-6)⟩ :=
  dockWin109 (by omega) (m:=true) (by decide)

theorem fifthNode_1 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,12,(-5,-3),(-7,-4)⟩ :=
  dockWin109 (by omega) (m:=true) (by decide)

theorem fifthNode_2 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,12,(-5,-3),(-6,-6)⟩ :=
  dockWin109 (by omega) (m:=true) (by decide)

theorem fifthNode_3 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,12,(-4,-3),(-7,-5)⟩ :=
  dockWin109 (by omega) (m:=false) (by decide)

theorem fifthNode_4 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,12,(-4,-3),(-7,-4)⟩ :=
  dockWin109 (by omega) (m:=false) (by decide)

theorem fifthNode_5 {t : ℕ} (big : 38≤t) : Goal109 t ⟨4,12,(-4,-3),(-5,-5)⟩ :=
  dockWin109 (by omega) (m:=false) (by decide)

#print axioms fifthNode_5
end OMA.S_oeis_a225551.FifthRecovery
