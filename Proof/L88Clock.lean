import L88Game
import L87Wing

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower69 SolLower71 SolLower72
  SolLower81 SolLower84 SolLower86 SolLower87
open private apart41 changed41 from L41Rebate
open private mateEdge from L6Ledger

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2300000

/-- For a side that could still be a killing edge, this is a bound
on the number of White turns that need not be productive Kings.
It is a common bound on each surviving side, not a sum over sides. -/
def ClockSlack88 (n k : ℕ) (allow : ℤ) (w b : P45) : Prop :=
  ∀ s, Eligible42 n k w b s → (k:ℤ)≤sideDist42 n s w+allow

theorem noLiveNoWin88 {n k : ℕ} {w q b : P45} (board : 2≤n)
    (st : Start n w q b) (none : ∀ s, ¬Eligible42 n k w b s) : ¬Win n k w q b := by
  intro win
  obtain ⟨s,h⟩ := hasEligible42 board st win
  exact none s h

/-- A last-chance clock cut: there are too few remaining Queen
relocations even if all are granted two layers on every face.
King moves are defended by the SAME held geometry on the original
clock. This closes a concrete class of branches without requiring
any further settlement charge at the cut. -/
theorem clockSlackCut88 {n k : ℕ} {F : R45} {w q b : P45} {allow : ℤ}
    (board : 2≤n) (lower : -1≤allow)
    (depth : ∀ s,2*allow+3≤F s) (room : width45 n F)
    (late : ClockSlack88 n k allow w b)
    (kept : Keep45 n (floors45 n F) q k w b)
    (st : Start n w q b) : ¬Win n k w q b := by
  induction k generalizing F w q b allow with
  | zero => exact fun win=>win.elim
  | succ k ih =>
    intro win
    obtain ⟨U,Q,m,live,all⟩ := win
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have mv : WMove n w q b U q := Or.inl km
      obtain ⟨f,rep,pane⟩ := keepKing45 kept km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨no,tail⟩ := all f rep
      have cl : ClockSlack88 n k allow U f := by
        intro s can
        have in' := late s (eligibleBack42 mv rep can)
        have step := whiteSide42 s mv
        omega
      exact ih lower depth room cl (pane.resolve_left no) (stepStart st mv rep no) tail
    · have eq := qm.1
      subst U
      have mv : WMove n w q b w Q := Or.inr qm
      have cl {f : P45} (rep : BMove n w Q b f) : ClockSlack88 n k (allow-1) w f := by
        intro s can
        have in' := late s (eligibleBack42 mv rep can)
        omega
      by_cases low : allow= -1
      · by_cases ex : ∃ f, BMove n w Q b f
        · obtain ⟨f,rep⟩ := ex
          obtain ⟨no,tail⟩ := all f rep
          apply noLiveNoWin88 board (stepStart st mv rep no) ?_ tail
          intro s h
          have v := cl rep s h
          unfold Eligible42 at h
          omega
        · have wall := mateEdge st mv (live.resolve_right ex) ex
          have west := keepAt45 kept .west
          have east := keepAt45 kept .east
          have south := keepAt45 kept .south
          have north := keepAt45 kept .north
          have a := depth .west
          have c := depth .east
          have d := depth .south
          have e := depth .north
          simp [Edge,OnBoard,sideDist42] at wall west east south north
          omega
      · have dep (s : Side42) : 2≤F s := by have h := depth s;omega
        obtain ⟨f,rep,pane⟩ := payStock68 (k:=k) dep room (keepAt45 kept)
          (noBQueen84 mv) (apartStart84 st)
        obtain ⟨no,tail⟩ := all f rep
        have smaller : width45 n (fun s=>F s-2) := widthDown68 room (fun _=>by omega)
        exact ih (allow:=allow-1) (by omega) (fun s=>by have h := depth s;omega)
          smaller (cl rep) (pane.resolve_left no).1 (stepStart st mv rep no) tail

/-- Parametric real-clock region of the already reached second
paid entrance. At each size check the exact addition of the
root's already spent white moves. No chosen earlier prefix
is claimed to be forced. -/
theorem oldMouthClockCut88 {l k : ℕ} {f : P45} {allow : ℤ}
    (big : 13≤l)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f)
    (st : Start (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) f)
    (lower : -1≤allow) (depth : 2*allow+3≤(l:ℤ)-10)
    (late : ClockSlack88 (2*l+1) k allow (loc72 l beforeW81) f) :
    ¬Win (2*l+1) k (loc72 l beforeW81) (loc72 l newQ81) f := by
  have box : Mouth81 (2*l+1) 1 (O81 l) (paidTwice81 l) := by
    show _
    unfold Mouth81
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      (try (intro s; cases s)) <;>
      simp [O81,loc72,pt71,diagC69,add45,paidTwice81,paid81,uf71,frame172,frame072,dec68,beforeB81] <;> omega
  have W : add45 (O81 l) (0,2)=loc72 l beforeW81 := by
    simp [O81,loc72,pt71,diagC69,add45,beforeB81,beforeW81] <;> omega
  have Q : add45 (O81 l) shapeQ81=loc72 l newQ81 := by
    simp [O81,loc72,pt71,diagC69,add45,beforeB81,newQ81,shapeQ81] <;> omega
  have held : Keep45 (2*l+1) (floors45 (2*l+1) (paidTwice81 l))
      (loc72 l newQ81) k (loc72 l beforeW81) f := by
    rcases finalMenu81 rep with left|right
    · have f' : f=add45 (O81 l) (-1,-1) := by
        rw [left]
        simp [O81,loc72,pt71,diagC69,add45,beforeB81,firstLeft81] <;> omega
      rw [←Q,f']
      exact mouthHold81 box (Or.inl rfl)
    · have f' : f=add45 (O81 l) (1,-1) := by
        rw [right]
        simp [O81,loc72,pt71,diagC69,add45,beforeB81,firstRight81] <;> omega
      rw [←Q,f']
      exact mouthHold81 box (Or.inr rfl)
  apply clockSlackCut88 (by omega) lower ?_ ?_ late held st
  · intro s
    cases s <;> simp [paidTwice81,paid81,frame172,frame072,uf71,dec68] <;> omega
  · simp [width45,paidTwice81,paid81,frame172,frame072,uf71,dec68]
    omega

#print axioms clockSlackCut88
#print axioms oldMouthClockCut88
end OMA.S_oeis_a225551.SolLower88
