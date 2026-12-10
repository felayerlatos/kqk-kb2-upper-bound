import RightAvoid
import RightStockWin
import RightExtraStockRoot
import RecoveryRoot

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper97 SolUpper98 SolUpper100 SolUpper109
set_option maxHeartbeats 4000000

private theorem allRemainingShapes {h c j : ℤ}
    (H : h=1 ∨ h=2) (C : 4≤c ∧ c≤9) (J : j=-2 ∨ j=-1 ∨ j=1) :
    (c=4 ∧ j=1) ∨ rightStockPositive h c j ∨ rightExtraStockPositive h c j := by
  have Cs : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
  rcases H with (rfl|rfl) <;> rcases Cs with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    rcases J with (rfl|rfl|rfl) <;> simp [rightStockPositive,rightExtraStockPositive]

/-- The only two ports not closed by the checked books are omitted by the
guard on the last white king step, not by assuming them unreachable. -/
theorem rightGuardedInterior75 {t : ℕ} (big : 38≤t) : rightAvoidInterior t := by
  intro i x y W lo hi cap sw x0 y0 avoid
  let h := (t:ℤ)-2-y
  let c := (t:ℤ)+2-x
  let j := i-x
  by_cases deep : 8≤h
  · exact rightDeepAll75 big W lo hi cap sw x0 y0 deep
  by_cases seven : h=7
  · exact rightWholeSeventh75 big W lo hi sw x0 seven
  by_cases six : h=6
  · exact rightWholeSixth75 big W lo hi sw x0 six
  by_cases five : h=5
  · exact rightWholeFifth75 big W lo hi sw five x0
  have H : h≤4 := by omega
  by_cases west : x≤15
  · exact rightLowSmallWest75 big W lo hi sw ⟨x0,west⟩ H
  by_cases far : 10≤c
  · exact rightLowFarBoard75 big W lo hi sw (by omega) far H
  by_cases known : closeCovered h j c
  · exact rightLowCloseBoard75 big W lo hi sw (by omega) H known
  have Y := sw.2.2.1
  unfold closeCovered at known
  have HS : h=1 ∨ h=2 := by omega
  have CS : 4≤c ∧ c≤9 := by omega
  have JS : j=-2 ∨ j=-1 ∨ j=1 := by omega
  rcases allRemainingShapes HS CS JS with skip|main|extra
  · exfalso
    exact avoid (by dsimp [c,j] at skip;omega)
  · exact rightStockBoard75 big main
  · exact rightExtraStockBoard75 big extra

theorem rightThirdReply75 {t : ℕ} (big : 38≤t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) :=
  rightRootAvoidCapped (by omega) (rightGuardedInterior75 big)

theorem firstThreeReplies75 {t : ℕ} (big : 38≤t) :
    let n := board98 t
    let B := ((t:ℤ),(t:ℤ))
    ((BMove n (1,1) (1,0) B (at98 t (-1,-1)) ∧
        Win n (3*t-5) (1,1) (1,0) (at98 t (-1,-1))) ∧
      (BMove n (1,1) (1,0) B (at98 t (-1,0)) ∧
        Win n (3*t-5) (1,1) (1,0) (at98 t (-1,0)))) ∧
    (BMove n (1,1) (1,0) B (at98 t (1,-1)) ∧
      Win n (3*t-5) (1,1) (1,0) (at98 t (1,-1))) := by
  dsimp only
  refine ⟨firstTwoReplies75 big,?_,rightThirdReply75 big⟩
  refine (rootFirstBlack97 (by omega) (by simp [board98];omega)).mpr ?_
  have E : ((at98 t (1,-1)).1-(t:ℤ),(at98 t (1,-1)).2-(t:ℤ))=((1,-1):P45) := by
    simp [at98,add45,Prod.ext_iff]
  rw [E]
  decide

#print axioms rightGuardedInterior75
#print axioms rightThirdReply75
#print axioms firstThreeReplies75
end OMA.S_oeis_a225551.NearWestRecovery
