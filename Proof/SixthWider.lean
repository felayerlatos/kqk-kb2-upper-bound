import SixthCut
import RightDeepMarch

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper98 SolUpper100 SolUpper105 SolUpper109 SolUpper110
open NearWestTrial NearWestRecovery FourthRecovery
set_option maxHeartbeats 24000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
local macro "rightWalk" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,sw100] at * <;> omega))

theorem followExactWide {n k : ℕ} {u v c M : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (mid : ∀ i x y, OnBoard n (i,v+1) → min c (x-1)≤i → i≤x+1 →
      sw100 n u v x y → i≤M → Win n k (i,v+1) (u,v) (x,y))
    (walk : ℕ)
    {i x y : ℤ} (wo : OnBoard n (i,v+1+(walk:ℤ)))
    (lo : min (c-(walk:ℤ)) (x-1)≤i) (hi : i≤x+1)
    (cap : i+(walk:ℤ)≤M) (band : sw100 n u v x y) :
    Win n (k+walk) (i,v+1+(walk:ℤ)) (u,v) (x,y) := by
  induction walk generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at lo wo cap ⊢
    exact mid i x y wo lo hi band cap
  | succ L ih =>
    let j := pressFile100 i x
    have step : |i-j|≤1 ∧ min i x≤j ∧ j≤max i x := by
      simp [j,pressFile100,min_def,max_def]
      repeat split
      all_goals (simp [abs_le];omega)
    have b : OnBoard n (x,y) := band.1
    have minj : 0≤min i x := le_min wo.1 b.1
    have maxj : max i x<(n:ℤ) := max_lt wo.2.1 b.2.1
    have jw : OnBoard n (j,v+1+(L:ℤ)) := by rightWalk
    have king : WMove n (i,v+1+((L+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(L:ℤ)) (u,v) := by
      left
      rightWalk
    have above : v<v+1+(L:ℤ) := by omega
    obtain ⟨f,g,adj,ok⟩ := swLive100 wall band
    refine ⟨_,_,king,Or.inr ⟨(f,g),(swReplies100 above band).2 ⟨adj,ok⟩⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨close,nb⟩ := (swReplies100 above band).1 m
    have track := pressCatch105 (f:=F) (by rightWalk) lo hi
    have rule : c-((L+1:ℕ):ℤ)+1=c-(L:ℤ) := by omega
    rw [rule] at track
    have capNext : j+(L:ℤ)≤M := by
      have sides := abs_le.mp step.1
      omega
    exact ⟨by rightWalk,ih jw track.1 track.2 capNext nb⟩

/-- The actual unchanged 2t−5-turn tail by the wider queen file. -/
def wideFiveTail75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
    min ((t:ℤ)-1) (x-1)≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y →
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y)

theorem wideFiveIncoming75 {t : ℕ} (big : 38≤t) (tail : wideFiveTail75 t) {a : ℤ}
    (A : 1≤a∧a≤5) {b : P45} (B : northSector 3 b) :
    Goal109 t ⟨a,a.toNat+6,(3,0),b⟩ := by
  let L : ℕ := t-1-a.toNat
  let h : ℤ := (t:ℤ)-2+1+(L:ℤ)
  have lEq : (L:ℤ)=(t:ℤ)-1-a := by dsimp [L];omega
  have hEq : h=(board98 t:ℤ)-1-a := by simp [board98,h,lEq];omega
  have leq : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  obtain ⟨bx,xx,yy,nd⟩ := B
  have frame : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2)
      ((t:ℤ)+b.1) ((t:ℤ)-2-b.2) := by
    simp [sw100,OnBoard,board98,box94] at *
    omega
  have start : OnBoard (board98 t) (a,h) := by rw [hEq];simp [OnBoard,board98];omega
  have base : Win (board98 t) (2*t-5+L) (a,h)
      ((t:ℤ)+3,(t:ℤ)-2) ((t:ℤ)+b.1,(t:ℤ)-2-b.2) := by
    exact followExactWide (n:=board98 t) (k:=2*t-5) (u:=(t:ℤ)+3) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (M:=(t:ℤ)-1) (by simp [board98];omega)
      (by intro i x y w g r z cap; rw [leq] at w ⊢; exact tail i x y w g r cap z)
      L (i:=a) (x:=(t:ℤ)+b.1) (y:=(t:ℤ)-2-b.2)
      start (by exact (min_le_left ..).trans (by omega))
      (by simp [box94] at bx;omega) (by omega) frame
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  unfold Goal109
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,L,Prod.ext_iff,lEq,hEq] at *) <;> omega

theorem lastSeatIfWideFive75 {t : ℕ} (big : 38≤t) (tail : wideFiveTail75 t) :
    lastCentreSeat75 t :=
  oneStep109 (by omega) (u:=some (3,0)) (F:=[(1,1),(-1,1),(0,2),(-1,2)]) (by decide)
    ⟨wideFiveIncoming75 (a:=1) big tail (by decide) (by decide),
      wideFiveIncoming75 (a:=1) big tail (by decide) (by decide),
      wideFiveIncoming75 (a:=1) big tail (by decide) (by decide),
      wideFiveIncoming75 (a:=1) big tail (by decide) (by decide),True.intro⟩

/-- The only new file of lag three is the extreme file under the wider Queen.
For all other files the inherited lag remains at most two. -/
theorem wideFiveLag {t : ℕ} {i x y : ℤ}
    (lo : min ((t:ℤ)-1) (x-1)≤i) (cap : i≤(t:ℤ)-1)
    (B : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y) :
    x-2≤i ∨ (x=(t:ℤ)+2 ∧ i=(t:ℤ)-1) := by
  have X := B.2.1
  rw [min_def] at lo
  split at lo <;> omega

#print axioms lastSeatIfWideFive75
#print axioms wideFiveLag
end OMA.S_oeis_a225551.SixthRecovery
