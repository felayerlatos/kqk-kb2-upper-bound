import U91Atlas
import U91Counter

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun SolLower45 SolLower90
open EdgeBridge (tr After)
open private swapAttack swapBlack from SolRules

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2800000

structure Station91 where
  h : ℤ
  gap : ℤ
  roof : ℤ
  southLean : Bool
  hull : Hull91
  ticks : ℕ
deriving DecidableEq

def Station91.w (g : Station91) : P45 := (0,g.h)
def Station91.q (g : Station91) : P45 := (g.gap,g.roof)
def Station91.b (g : Station91) : P45 :=
  if g.southLean then (g.gap-2,g.roof-1) else (g.gap-1,g.roof-2)


def stations91 : List Station91 := [
  ⟨4,7,10,false,⟨-11,15,13⟩,22⟩,
  ⟨3,6,8,false,⟨-7,11,8⟩,17⟩,
  ⟨3,6,8,true,⟨-10,10,8⟩,21⟩,
  ⟨3,7,8,true,⟨-8,12,8⟩,18⟩,
  ⟨3,8,8,true,⟨-8,13,13⟩,18⟩,
  ⟨4,6,9,false,⟨-9,11,9⟩,20⟩,
  ⟨3,7,9,true,⟨-10,12,9⟩,22⟩,
  ⟨4,7,9,false,⟨-8,13,9⟩,19⟩,
  ⟨5,7,10,true,⟨-11,15,10⟩,21⟩
]

theorem stationAfter91 {n : ℕ} {i : ℤ} {s : Station91}
    (present : s∈stations91) (room : Room91 n i s.hull) :
    After n s.ticks (tr i s.w) (tr i s.q) (tr i s.b) := by
  simp only [stations91,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gate91_0 room
  · exact gate91_1 room
  · exact gate91_2 room
  · exact gate91_3 room
  · exact gate91_4 room
  · exact gate91_5 room
  · exact gate91_6 room
  · exact gate91_7 room
  · exact gate91_8 room

theorem moreAfter91 {n k l : ℕ} {w q b : P45} (h : After n k w q b) (le : k≤l) :
    After n l w q b := ⟨h.1,fun f m=>⟨(h.2 f m).1,liftBudget (h.2 f m).2 le⟩⟩

/-- A dynamic trigger checks both physical-side clearance and the actual
unused clock. Neither the row nor a nominal bank by itself suffices. -/
def Ready91 (n k : ℕ) (a : Arm90) : Prop :=
  ∃ s∈stations91, s.h=a.h ∧ s.gap=a.u-a.i ∧ s.roof=a.v ∧ s.southLean=a.south ∧
    Room91 n a.i s.hull ∧ s.ticks≤k

theorem readyAfter91 {n k : ℕ} {a : Arm90} (h : Ready91 n k a) :
    After n k a.w a.q a.b := by
  obtain ⟨s,mem,hh,gg,vv,oo,room,clock⟩ := h
  have w : tr a.i s.w=a.w := by simp [tr,Station91.w,Arm90.w,hh]
  have q : tr a.i s.q=a.q := by simp [tr,Station91.q,Arm90.q,gg,vv]
  have b : tr a.i s.b=a.b := by
    simp only [Station91.b,Arm90.b,oo]
    cases a.south <;> simp [tr,gg,vv] <;> omega
  simpa only [w,q,b] using moreAfter91 (stationAfter91 mem room) clock

/-- A cut may be installed at the first certified station in any
existing escort recursion. Advancing is legal only on the negative
test branch; early success spends no further escort tempo. -/
def UntilStation91 (n : ℕ) (other : ℕ → Arm90 → Prop) : ℕ → Arm90 → Prop
  | 0,a => Ready91 n 0 a ∨ other 0 a
  | k+1,a => Ready91 n (k+1) a ∨ other (k+1) a ∨
      (¬Ready91 n (k+1) a ∧ a.fit n ∧
       ∀ f,BMove n a.w a.q a.b f → ∃ c,c.b=f ∧
       WMove n a.w a.q f c.w c.q ∧
       (c=a.cross ∨ ∃ d e,Back90 a d e ∧ c=a.copy d e) ∧ UntilStation91 n other k c)

theorem firstReady91 {n k : ℕ} {a : Arm90} {other : ℕ → Arm90→Prop}
    (h : Escort90 n other k a) : UntilStation91 n other k a := by
  classical
  induction k generalizing a with
  | zero => exact Or.inr h
  | succ k ih =>
    by_cases yes : Ready91 n (k+1) a
    · exact Or.inl yes
    · rcases h with final|⟨fit,step⟩
      · exact Or.inr (Or.inl final)
      · refine Or.inr (Or.inr ⟨yes,fit,?_⟩)
        intro f next
        obtain ⟨c,atB,m,style,follow⟩ := step f next
        exact ⟨c,atB,m,style,ih follow⟩

theorem firstReadySound91 {n k : ℕ} {a : Arm90} {other : ℕ → Arm90→Prop}
    (h : UntilStation91 n other k a)
    (finish : ∀ r c,other r c → After n r c.w c.q c.b) : After n k a.w a.q a.b := by
  induction k generalizing a with
  | zero =>
    rcases h with yes|last
    · exact readyAfter91 yes
    · exact finish _ _ last
  | succ k ih =>
    rcases h with yes|last|⟨_,fit,step⟩
    · exact readyAfter91 yes
    · exact finish _ _ last
    · refine ⟨Or.inr (armedLive90 fit),?_⟩
      intro f rep
      obtain ⟨c,atB,m,_,follow⟩ := step f rep
      refine ⟨armedKeepsQueen90 fit rep,?_⟩
      have tail : After n k c.w c.q f := by simpa only [atB] using ih follow
      exact ⟨c.w,c.q,m,tail⟩

/-- Either true edge may be used, and different Black replies may
certify on different edges. Four involutive board views. -/
inductive View91 where | south | north | west | east

open DeepArrival.FileMirror (rot attack black rotateWin)

def view91 (n : ℕ) (s : View91) (p : P45) : P45 :=
  match s with
  | .south => p
  | .north => (rot n p.swap).swap
  | .west => p.swap
  | .east => rot n (rot n p).swap

theorem viewTwice91 (n : ℕ) (s : View91) (p : P45) :
    view91 n s (view91 n s p)=p := by
  cases s <;> ext <;> simp [view91,rot,Prod.swap]

theorem viewWin91 {n k : ℕ} {w q b : P45} (s : View91) (h : Win n k w q b) :
    Win n k (view91 n s w) (view91 n s q) (view91 n s b) := by
  cases s
  · exact h
  · exact swapWin (rotateWin (swapWin h))
  · exact swapWin h
  · exact rotateWin (swapWin (rotateWin h))

theorem viewAttack91 {n : ℕ} {w q b : P45} (s : View91) (h : Attacked w q b) :
    Attacked (view91 n s w) (view91 n s q) (view91 n s b) := by
  cases s
  · exact h
  · exact swapAttack (attack (n:=n) (swapAttack h))
  · exact swapAttack h
  · exact attack (n:=n) (swapAttack (attack (n:=n) h))

theorem viewBlack91 {n : ℕ} {w q b f : P45} (s : View91) (h : BMove n w q b f) :
    BMove n (view91 n s w) (view91 n s q) (view91 n s b) (view91 n s f) := by
  cases s
  · exact h
  · exact swapBlack (black (swapBlack h))
  · exact swapBlack h
  · exact black (swapBlack (black h))

theorem viewAfter91 {n k : ℕ} {w q b : P45} (s : View91) (h : After n k w q b) :
    After n k (view91 n s w) (view91 n s q) (view91 n s b) := by
  refine ⟨h.1.imp (viewAttack91 s) (fun ⟨f,m⟩=>⟨view91 n s f,viewBlack91 s m⟩),?_⟩
  intro f mv
  have m : BMove n w q b (view91 n s f) := by
    simpa only [viewTwice91] using viewBlack91 s mv
  obtain ⟨neq,win⟩ := h.2 _ m
  exact ⟨fun e=>neq (by simp only [e,viewTwice91]),
    by simpa only [viewTwice91] using viewWin91 s win⟩

theorem switchOnReply91 {n k : ℕ} {w q b : P45}
    (live : Attacked w q b ∨ ∃ f,BMove n w q b f)
    (cover : ∀ f,BMove n w q b f → f≠q ∧
      ∃ s,Win n k (view91 n s w) (view91 n s q) (view91 n s f)) :
    After n k w q b := by
  refine ⟨live,?_⟩
  intro f m
  obtain ⟨neq,s,tail⟩ := cover f m
  exact ⟨neq,by simpa only [viewTwice91] using viewWin91 s tail⟩

theorem mainRoofPortable91 {r : ℕ} (size : 4≤r) :
    After (4*r+15) (2*r+15) (beforeJam90 r).w (beforeJam90 r).q (beforeJam90 r).b := by
  have fit : Room91 (4*r+15) (2*(r:ℤ)+4) ⟨-11,15,13⟩ := by
    simp [Room91]
    omega
  have budget : 22≤2*r+15 := by omega
  have qx : 2*(r:ℤ)+4+7=2*(r:ℤ)+11 := by omega
  have bx : 2*(r:ℤ)+4+6=2*(r:ℤ)+11-1 := by omega
  simpa [tr,beforeJam90,Arm90.w,Arm90.q,Arm90.b,qx,bx] using moreAfter91 (gate91_0 fit) budget

theorem mainRoofReceipt91 {r : ℕ} (size : 4≤r) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 10 (4*r) (earlyArm90 (2*r+8)) (beforeJam90 r) ∧
    upperT90 (4*r+15)-5=4*r+(2*r+15) ∧
    After (4*r+15) (2*r+15) (beforeJam90 r).w (beforeJam90 r).q (beforeJam90 r).b :=
  ⟨(earlierJamBudget90 (by omega : 2≤r)).1,(earlierJamBudget90 (by omega : 2≤r)).2.2,
    mainRoofPortable91 size⟩

/-- The window-and-clock test rejects the actual bad simultaneous
West/South stop. Even a reflection of a certified gate cannot
turn the demonstrated attacking time into a win. -/
theorem badRoofNotReady91 {r V : ℕ} (size : 9≤V ∧ V≤2*r+6) :
    ¬Ready91 (4*r+15) (V-3) (coldGate91 r V) := by
  intro h
  have receive := readyAfter91 h
  have bad := fixedGateDead91 size
  exact bad.2.2 (receive.2 _ bad.2.1).2

#print axioms stationAfter91
#print axioms readyAfter91
#print axioms firstReady91
#print axioms firstReadySound91
#print axioms viewAfter91
#print axioms switchOnReply91
#print axioms mainRoofReceipt91
#print axioms badRoofNotReady91
end OMA.S_oeis_a225551.SolUpper91

