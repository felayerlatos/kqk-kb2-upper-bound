import RightSixBook
import RightSeven

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 28000000

theorem rightWholeSixth75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (X : 1≤x) (row : (t:ℤ)-2-y=6) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  by_cases near : x≤15 ∨ (t:ℤ)+2-x<10
  · exact rightRoofKnown75 big on lo hi frame (Or.inr ⟨row,near⟩) X
  have east := frame.2.1
  have V := rightSixFar (n:=board98 t) (k:=arriveClock109 t 4) (x:=x) (y:=y)
    (j:=i-x) (c:=(t:ℤ)+2-x)
    (by simp [board98];omega) (by simp [board98];omega)
    (by omega) (by omega) (by simp [arriveClock109];omega) (by simp [arriveClock109,board98];omega)
  convert V using 1 <;> simp [shift110,zero110,Prod.ext_iff] <;> omega

def rightFirstFourOnly75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → x-2≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → 1≤x → 1≤y →
    (t:ℤ)-2-y≤4 →
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem rightRootFirstFourOnly75 {t : ℕ} (big : 38≤t) (P : rightFirstFourOnly75 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  refine rightRootFromLowRoof75 big ?_
  intro i x y ON lo hi cap sw x0 y0 H known
  by_cases row : (t:ℤ)-2-y=6
  · exact rightWholeSixth75 big ON lo hi sw x0 row
  · have z : (t:ℤ)-2-y≠5 := fun g=>known (Or.inl g)
    exact P i x y ON lo hi cap sw x0 y0 (by omega)

#print axioms rightWholeSixth75
#print axioms rightRootFirstFourOnly75
end OMA.S_oeis_a225551.NearWestRecovery
