import RightBand

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 25000000

theorem rightDeepAll75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (cap : i≤(t:ℤ)-1) (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (X : 1≤x) (Y : 1≤y) (h : 8≤(t:ℤ)-2-y) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  by_cases deep : 12≤(t:ℤ)-2-y
  · exact rightAllDeepFromTwelve75 big on lo hi cap frame X Y deep
  let s : ℤ := (t:ℤ)-2
  have Bd : ((board98 t):ℤ)=2*s+3 := by simp [s,board98];omega
  have A : 36≤s := by dsimp [s];omega
  have H : 8≤s-y ∧ s-y≤11 := by dsimp [s];omega
  have e : x≤s+3 := by have b:=frame.2.1;dsimp [s];omega
  have ck : (2*s-1).toNat=arriveClock109 t 4 := by dsimp [s,arriveClock109];omega
  have wy : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have Q : (s+4,s)=((t:ℤ)+2,(t:ℤ)-2) := by simp [s,Prod.ext_iff];omega
  by_cases left : x≤8
  · have W : OnBoard (board98 t) (x+(i-x),s+1) := by simpa [wy] using on
    have win := rightCornerCut (n:=board98 t) (s:=s) (x:=x) (y:=y) (j:=i-x)
      Bd A Y h X left (by omega) W
    simpa [ck,wy,Q] using win
  by_cases west : x≤11
  · exact rightWestBoard big on lo hi ⟨X,by omega⟩ (by omega) (by omega)
  · have win := rightBandDrop (n:=board98 t) (s:=s) (x:=x) (y:=y) (i:=i)
      Bd A H (by omega) e Y (by omega) lo hi (by rwa [wy])
    simpa [ck,wy,Q] using win

def rightRoofRemaining75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → x-2≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → 1≤x → 1≤y →
    (t:ℤ)-2-y≤7 →
    ¬((t:ℤ)-2-y=5 ∨ (t:ℤ)-2-y=6 ∧ (x≤15 ∨ (t:ℤ)+2-x<10)) →
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem rightRootFromRoof75 {t : ℕ} (big : 38≤t) (P : rightRoofRemaining75 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  refine rightRootCapped (by omega) ?_
  intro i x y ON lo hi cap sw x0 y0
  by_cases deep : 8≤(t:ℤ)-2-y
  · exact rightDeepAll75 big ON lo hi cap sw x0 y0 deep
  by_cases roof : (t:ℤ)-2-y=5 ∨ (t:ℤ)-2-y=6 ∧ (x≤15 ∨ (t:ℤ)+2-x<10)
  · exact rightRoofKnown75 big ON lo hi sw roof x0
  · exact P i x y ON lo hi cap sw x0 y0 (by omega) roof

#print axioms rightRootFromRoof75
#print axioms rightDeepAll75
end OMA.S_oeis_a225551.NearWestRecovery
