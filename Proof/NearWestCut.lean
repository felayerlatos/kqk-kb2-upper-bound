import NearWestBook
import U112Walk

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper111 SolUpper112
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 10000000

def cutRowsNW (t : ℕ) (y : ℤ) : Prop :=
  y=(t:ℤ)-5 ∨ y=(t:ℤ)-6

/-- Stronger raw cost for the near-west part alone. This bound is
from the actual original pre-cut state, not after a free queen slide. -/
theorem closeNearWestNW {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (x0 : 1≤x) (x8 : x≤8) (row : cutRowsNW t y) (lag : |i-x|≤1) :
    Win (board98 t) (2*x+7).toNat (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let h : ℤ := (t:ℤ)-2-y
  have rowH : h=3 ∨ h=4 := by unfold cutRowsNW at row;dsimp [h];omega
  have rowLo : 3≤h := by omega
  have geometry : (board98 t:ℤ)=2*(t:ℤ)-1 := by
    simp only [board98]
    omega
  have B := cutSoundNW nearWestRows nearWestCount nearWestChecked nearWestLookup
    (n:=board98 t) (x:=x) (y:=y) (c:=(t:ℤ)+1-x) (h:=h) (j:=i-x)
    (by omega) x0 (by omega) rowLo lag (by omega)
    (by dsimp [h] at rowH;omega) (by dsimp [h] at rowH;omega)
    (nearWestEntryChecked x0 x8 rowH lag)
  convert B using 1 <;> simp [h,shift110,zero110,Prod.ext_iff] <;> omega

/-- All legal old-frame states at the third or fourth row, including
the actual west file and the old far bands. The cap is the original
march's horizontal invariant. -/
theorem closeRowsNW {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (row : cutRowsNW t y)
    (board : OnBoard (board98 t) (i,(t:ℤ)-1))
    (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (frame : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  have nonneg := frame.1.1
  by_cases west : x=0
  · exact knownReceivers105 (by omega) board lag frame (Or.inr (Or.inl west))
  by_cases middle : x≤8
  · have v := closeNearWestNW big (by omega) middle row lag
    exact liftBudget v (by omega)
  rcases row with h|h
  · subst y
    exact thirdRowWide111 big lag (by omega) frame
  · exact fourthReachable112 ⟨big,h,by omega⟩ cap lag frame

#print axioms closeNearWestNW
#print axioms closeRowsNW
end OMA.S_oeis_a225551.NearWestTrial
