import L88Closed

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower71 SolLower72 SolLower81 SolLower86 SolLower87

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g88root" : tactic =>
  `(tactic| (simp [O81,Mouth81,loc72,pt71,diagC69,add45,paidTwice81,paid81,uf71,
    frame172,frame072,dec68,beforeB81,beforeW81,newQ81,firstLeft81,firstRight81,
    shapeQ81,Eligible42,sideDist42,Prod.ext_iff,OnBoard,KAdj,abs_le,DefenseLine] at * <;> omega))

/-- Same rooted line and original bill, with arbitrary carried
capped history. This strong class saves one floor layer versus
the generic clock cut when other viable killing edges begin one behind. -/
theorem authoredMouth88 {l k : ℕ} {a : ℤ} {f : P45}
    (big : 13≤l)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f)
    (st : Start (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) f)
    (low : -1≤a) (depth : 2*a+2≤(l:ℤ)-10)
    (other : OtherEdgeSlack88 (2*l+1) k a (loc72 l beforeW81) f)
    (late : ClockSlack88 (2*l+1) k a (loc72 l beforeW81) f)
    (g : Side42 → Meter88) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ))
      (l-1+delay72 l+7) 4 (loc72 l beforeW81) (loc72 l newQ81) f ∧
    CheapClosed88 (2*l+1) (frame072 l) k
      ⟨loc72 l beforeW81,loc72 l newQ81,f,paidTwice81 l,book172,7,3,2⟩ g := by
  obtain ⟨path,_,bill,_⟩ := afterOldTwoFeesQuiet87 big rep
  refine ⟨path,?_⟩
  have box : Mouth81 (2*l+1) 1 (O81 l) (paidTwice81 l) := by
    refine ⟨by g88root,by g88root,by g88root,by g88root,?_⟩
    intro s
    cases s <;> g88root
  have deep (s : Side42) : 2*a+2≤paidTwice81 l s := by cases s <;> g88root
  have w : add45 (O81 l) (0,2)=loc72 l beforeW81 := by g88root
  have q : add45 (O81 l) shapeQ81=loc72 l newQ81 := by g88root
  have core {e : ℤ} (dir : e= -1 ∨ e=1) (b : add45 (O81 l) (e,-1)=f) :
      CheapClosed88 (2*l+1) (frame072 l) k
        ⟨loc72 l beforeW81,loc72 l newQ81,f,paidTwice81 l,book172,7,3,2⟩ g := by
    have h := closeCurtain88 (k:=k) (j:=7) (by omega) (by decide) box dir (startCross88 dir)
      low deep (by simpa only [w,b] using other) (by simpa only [w,b] using late) bill
      (by simpa only [w,q,b] using st) g
    simpa only [w,q,b] using h
  rcases finalMenu81 rep with a|a
  · apply core (Or.inl rfl)
    rw [a]
    g88root
  · apply core (Or.inr rfl)
    rw [a]
    g88root

theorem oldMouthStart88 {l : ℕ} {f : P45} (big : 13≤l)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    Start (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) f := by
  rcases finalMenu81 rep with e|e <;> rw [e]
  all_goals
    refine ⟨by g88root,by g88root,by g88root,by g88root,by g88root,by g88root,by g88root,
      centre_not_attacked (by g88root)⟩

def oldStepOffer88 (n : ℕ) (s : Side42) (A B : P45) : Mark86 :=
  if sideDist42 n s A=sideDist42 n s B+1 then .forward else .off

def oldGapWords88 (l : ℕ) (s : Side42) : List Mark86 :=
  [.paid,oldStepOffer88 (2*l+1) s (loc72 l chaseW72) (loc72 l beforeW81),
    oldStepOffer88 (2*l+1) s (loc72 l shortW72) (loc72 l chaseW72),.paid]

def olderMeter88 (s : Side42) : Meter88 :=
  .active (some (cap88 (if s=.east then 2 else 5))) (cap88 0)

/-- The two real King turns were both eastward; to South/North
one advances and one does not. Do not initialize all faces
to the same value even though some have already retired. -/
theorem oldMeterMatches88 (l : ℕ) (s : Side42) : History88 (oldGapWords88 l s) (olderMeter88 s) := by
  have report :
      oldGapWords88 l s = (match s with
      | .west => [.paid,.off,.off,.paid]
      | .east => [.paid,.forward,.forward,.paid]
      | .south => [.paid,.off,.forward,.paid]
      | .north => [.paid,.forward,.off,.paid]) := by
    have X0 : (loc72 l shortW72).1=(l:ℤ)-5 := by simp [loc72,pt71,diagC69,add45,shortW72] <;> omega
    have X1 : (loc72 l chaseW72).1=(l:ℤ)-4 := by simp [loc72,pt71,diagC69,add45,chaseW72] <;> omega
    have X2 : (loc72 l beforeW81).1=(l:ℤ)-3 := by simp [loc72,pt71,diagC69,add45,beforeW81] <;> omega
    have Y0 : (loc72 l shortW72).2=(l:ℤ)-6 := by simp [loc72,pt71,diagC69,add45,shortW72] <;> omega
    have Y1 : (loc72 l chaseW72).2=(l:ℤ)-7 := by simp [loc72,pt71,diagC69,add45,chaseW72] <;> omega
    have Y2 : (loc72 l beforeW81).2=(l:ℤ)-6 := by simp [loc72,pt71,diagC69,add45,beforeW81] <;> omega
    have A0 (s : Side42) : (sideDist42 (2*l+1) s (loc72 l shortW72)=
      sideDist42 (2*l+1) s (loc72 l chaseW72)+1) ↔ (s=.east ∨ s=.south) := by
      cases s <;> simp [sideDist42,X0,X1,Y0,Y1] <;> omega
    have A1 (s : Side42) : (sideDist42 (2*l+1) s (loc72 l chaseW72)=
      sideDist42 (2*l+1) s (loc72 l beforeW81)+1) ↔ (s=.east ∨ s=.north) := by
      cases s <;> simp [sideDist42,X1,X2,Y1,Y2] <;> omega
    cases s <;> simp [oldGapWords88,oldStepOffer88,A0,A1]
  rw [report]
  cases s <;>
    exact .step (.step (.step (.step .nil rfl) rfl) rfl) (by decide)

/-- This is a parameterized branch theorem on both legal second
paid replies. Even West may be eligible; its clock is behind.
The spent clock is the original root's White-move count. -/
theorem originalPaidTail88 {l k : ℕ} {f : P45}
    (big : 13≤l) (cut : 2*k+24≤3*l)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ))
      (l-1+delay72 l+7) 4 (loc72 l beforeW81) (loc72 l newQ81) f ∧
      CheapClosed88 (2*l+1) (frame072 l) k
        ⟨loc72 l beforeW81,loc72 l newQ81,f,paidTwice81 l,book172,7,3,2⟩ olderMeter88 := by
  let a : ℤ := ((l:ℤ)-12)/2
  have low : -1≤a := by dsimp [a];omega
  have depth : 2*a+2≤(l:ℤ)-10 := by dsimp [a];omega
  have late : ClockSlack88 (2*l+1) k a (loc72 l beforeW81) f := by
    intro s _
    cases s <;> dsimp [a] <;> g88root
  have spare : OtherEdgeSlack88 (2*l+1) k a (loc72 l beforeW81) f := by
    intro s ne _
    cases s <;> (first | contradiction | (dsimp [a];g88root))
  exact authoredMouth88 big rep (oldMouthStart88 big rep) low depth spare late olderMeter88

/-- A useful numeric audit: at 37 both legal replies are covered
with 15 White turns left, after 25 K and 4 Q at the original root.
The left reply still has West and South eligible. -/
theorem rooted37Fifteen88 {f : P45}
    (rep : BMove 37 (15,12) (15,11) (15,10) f) :
    RootLine38 37 (0,0) (1,0) (19,19) 25 4 (15,12) (15,11) f ∧
      ¬Win 37 15 (15,12) (15,11) f := by
  have w : loc72 18 beforeW81=(15,12) := by decide
  have q : loc72 18 newQ81=(15,11) := by decide
  have b : loc72 18 beforeB81=(15,10) := by decide
  have actual : BMove (2*18+1) (loc72 18 beforeW81) (loc72 18 newQ81) (loc72 18 beforeB81) f := by
    simpa only [w,q,b] using rep
  have out := originalPaidTail88 (l:=18) (k:=15) (by decide) (by decide) actual
  exact ⟨by simpa [w,q,delay72,orig38] using out.1,by simpa only [w,q] using out.2.notWin⟩

#print axioms oldMeterMatches88
#print axioms authoredMouth88
#print axioms originalPaidTail88
#print axioms rooted37Fifteen88
end OMA.S_oeis_a225551.SolLower88
