import RightSmallWest
import RightExtraStockPorts

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper98 SolUpper100 SolUpper102 SolUpper104 SolUpper109
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def rightExtraStockPositive (h c j : ℤ) : Prop :=
  (h=1 ∧ c=5 ∧ j=-2) ∨
  (h=1 ∧ c=6 ∧ j=-2)

theorem rightExtraStockBoard75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (good : rightExtraStockPositive ((t:ℤ)-2-y) ((t:ℤ)+2-x) (i-x)) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have board : (board98 t:ℤ)=2*s+3 := by simp [board98,s];omega
  have size : 36≤s := by dsimp [s];omega
  unfold rightExtraStockPositive at good
  rcases good with ⟨H0,C0,J0⟩|⟨H1,C1,J1⟩
  · have z := rightExtraStockHub_0 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightExtraStockHub_1 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
#print axioms rightExtraStockBoard75

end OMA.S_oeis_a225551.NearWestRecovery
