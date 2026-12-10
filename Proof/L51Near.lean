import L51Geometry

namespace OMA.S_oeis_a225551.SolLower51
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50
open private reverseHop47 from L47Fan
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def ns51 (L : ℤ) (g : ℕ) (p : P45) : P45 :=
  loc45 L ((g:ℤ)+1+p.1) (-(g:ℤ)+p.2)

local macro "seat51" : tactic =>
  `(tactic| (simp [ns51,wMarch50,bMarch50,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem nsLine51 (L : ℤ) (g : ℕ) (u v : P45) :
    DefenseLine (ns51 L g u) (ns51 L g v) ↔ DefenseLine u v := by
  simp [ns51,loc45,DefenseLine] <;> omega

def TallQueen51 (L : ℤ) (g : ℕ) (q : P45) : Prop :=
  q=ns51 L g (-1,-6) ∨ q=ns51 L g (-1,-1) ∨ q=ns51 L g (-1,4)

/-- After the first north step, a new Queen can be answered by
capture or by one of the whole five non-east slots. White is still
two rows below every one of the five. -/
private theorem northFan51 {n g : ℕ} {L : ℤ} {Q : P45}
    (board : (n:ℤ)=2*L+1) (room : (g:ℤ)+7≤L)
    (onQ : OnBoard n Q) (ne : Q≠ns51 L g (0,1)) :
    ∃ f, BMove n (ns51 L g (-1,-2)) Q (ns51 L g (0,1)) f ∧
      (f=Q ∨ f.1≤(ns51 L g (0,1)).1) := by
  by_cases adj : KAdj Q (ns51 L g (0,1))
  · refine ⟨Q,⟨onQ,reverseHop47 adj,by seat51,by seat51,Or.inl rfl⟩,Or.inl rfl⟩
  let b := ns51 L g (0,1)
  let q : P45 := (Q.1-b.1,Q.2-b.2)
  have close : ¬KAdj q (0,0) := by
    intro h
    apply adj
    simp [q,b,KAdj,Prod.ext_iff,abs_le] at h ⊢
    omega
  have notSame : q≠(0,0) := by intro e; exact ne (by dsimp [q,b] at e; seat51)
  obtain ⟨f,hf,off⟩ := freeFive51 notSame close
  let F := ns51 L g (f.1,f.2+1)
  have nonray : ¬DefenseLine Q F := by
    intro r
    apply off
    simp [q,F,b,ns51,loc45,DefenseLine] at r ⊢
    omega
  have slot := hf
  unfold FanSlot51 at slot
  rcases slot with fx|fx|fx|fx|fx <;>
    exact ⟨F,⟨by dsimp [F]; rw [fx]; seat51,by dsimp [F]; rw [fx]; seat51,
      by dsimp [F]; rw [fx]; seat51,by dsimp [F]; rw [fx]; seat51,
      Or.inr (centre_not_attacked nonray)⟩,Or.inr (by dsimp [F]; rw [fx]; seat51)⟩

/-- With only East left, the black response never advances East.
The next White King move uses exactly the same north seat for all directions. -/
private theorem northThenClose51 {n g k : ℕ} {L : ℤ} {q : P45}
    (board : (n:ℤ)=2*L+1) (room : (g:ℤ)+7≤L)
    (clock : (k:ℤ)≤L-(g:ℤ)-1) (qshape : TallQueen51 L g q)
    (st : Start n (ns51 L g (-1,-2)) q (ns51 L g (0,1)))
    (only : ∀ a, Eligible42 n (k+1) (ns51 L g (-1,-2)) (ns51 L g (0,1)) a → a=.east) :
    ¬Win n (k+1) (ns51 L g (-1,-2)) q (ns51 L g (0,1)) := by
  intro win
  obtain ⟨U,V,mv,_,all⟩ := win
  have stops {f : P45} (hop : BMove n U V (ns51 L g (0,1)) f)
      (x : f.1≤(ns51 L g (0,1)).1) : False := by
    obtain ⟨no,tail⟩ := all f hop
    obtain ⟨a,can⟩ := hasEligible42 (by omega : 2≤n) (stepStart st mv hop no) tail
    have e := only a (eligibleBack42 mv hop can)
    subst a
    have b := can.1
    seat51
  rcases mv with king|queen
  · have e := king.1
    subst V
    have move := king.2.2.1
    have off : ¬DefenseLine q (ns51 L g (0,2)) := by
      rcases qshape with h|h|h <;> subst q <;> seat51
    have r : BMove n U q (ns51 L g (0,1)) (ns51 L g (0,2)) :=
      ⟨by seat51,by seat51,by seat51,by seat51,Or.inr (centre_not_attacked off)⟩
    exact stops r rfl.le
  · have e := queen.1
    subst U
    obtain ⟨f,r,cap⟩ := northFan51 board room queen.2.1 queen.2.2.2.1
    rcases cap with a|b
    · exact ((all f r).1 a).elim
    · exact stops r b

/-- Complete two-round clock kernel for the stable near seat.
If the white Queen covers both immediately retiring seats, the
same north reply retains a non-east choice on the following round. -/
theorem nearKernel51 {n g k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+7≤L) (clock : (k:ℤ)≤L-(g:ℤ)-1) :
    ¬Win n (k+2) (ns51 L g (-1,-2)) (ns51 L g (4,-1)) (ns51 L g (0,0)) := by
  intro win
  have st : Start n (ns51 L g (-1,-2)) (ns51 L g (4,-1)) (ns51 L g (0,0)) :=
    ⟨by seat51,by seat51,by seat51,by seat51,by seat51,by seat51,by seat51,
      centre_not_attacked (by seat51)⟩
  obtain ⟨U,V,mv,_,all⟩ := win
  have nn : 2≤n := by omega
  have neverN : ¬Eligible42 n (k+2) (ns51 L g (-1,-2)) (ns51 L g (0,0)) .north := by seat51
  have neverW : ¬Eligible42 n (k+2) (ns51 L g (-1,-2)) (ns51 L g (0,0)) .west := by seat51
  have stops {f : P45} (rep : BMove n U V (ns51 L g (0,0)) f)
      (east : f.1≤(ns51 L g (-1,0)).1) (south : (ns51 L g (0,0)).2≤f.2) : False := by
    obtain ⟨no,tail⟩ := all f rep
    obtain ⟨a,can⟩ := hasEligible42 nn (stepStart st mv rep no) tail
    have before := eligibleBack42 mv rep can
    cases a with
    | north => exact neverN before
    | west => exact neverW before
    | east => have d := can.1; seat51
    | south => have d := can.1; seat51
  rcases mv with king|queen
  · have e := king.1
    subst V
    have move := king.2.2.1
    have rep : BMove n U (ns51 L g (4,-1)) (ns51 L g (0,0)) (ns51 L g (-1,1)) :=
      ⟨by seat51,by seat51,by seat51,by seat51,
        Or.inr (centre_not_attacked (by seat51))⟩
    exact stops rep (by seat51) (by seat51)
  · have e := queen.1
    subst U
    by_cases a : ¬DefenseLine V (ns51 L g (-1,0))
    · have rep : BMove n (ns51 L g (-1,-2)) V (ns51 L g (0,0)) (ns51 L g (-1,0)) :=
        ⟨by seat51,by seat51,by seat51,by seat51,Or.inr (centre_not_attacked a)⟩
      exact stops rep (by seat51) (by seat51)
    by_cases b : ¬DefenseLine V (ns51 L g (-1,1))
    · have rep : BMove n (ns51 L g (-1,-2)) V (ns51 L g (0,0)) (ns51 L g (-1,1)) :=
        ⟨by seat51,by seat51,by seat51,by seat51,Or.inr (centre_not_attacked b)⟩
      exact stops rep (by seat51) (by seat51)
    let B := ns51 L g (0,0)
    let q : P45 := (V.1-B.1,V.2-B.2)
    have atQ : ns51 L g q=V := by dsimp [q,B]; seat51
    have old := reachLine51 queen.2.2.2.2
    have ray := (nsLine51 L g (4,-1) q).1 (by rw [atQ]; exact old)
    have l := (nsLine51 L g q (-1,0)).1 (by rw [atQ]; exact Classical.not_not.1 a)
    have h := (nsLine51 L g q (-1,1)).1 (by rw [atQ]; exact Classical.not_not.1 b)
    have shape : TallQueen51 L g V := by
      rw [←atQ]
      rcases westPairRays51 ray l h with e|e|e
      · exact Or.inl (congrArg (ns51 L g) e)
      · exact Or.inr (Or.inl (congrArg (ns51 L g) e))
      · exact Or.inr (Or.inr (congrArg (ns51 L g) e))
    have off : ¬DefenseLine V (ns51 L g (0,1)) := by
      rcases shape with e|e|e <;> rw [e] <;> simp [ns51,loc45,DefenseLine] <;> omega
    have r : BMove n (ns51 L g (-1,-2)) V (ns51 L g (0,0)) (ns51 L g (0,1)) :=
      ⟨by seat51,by seat51,by seat51,by seat51,Or.inr (centre_not_attacked off)⟩
    obtain ⟨no,tail⟩ := all _ r
    apply northThenClose51 board room clock shape (stepStart st (Or.inr queen) r no) ?_ tail
    intro a can
    have before := eligibleBack42 (Or.inr queen) r can
    cases a with
    | east => rfl
    | north => exact (neverN before).elim
    | west => exact (neverW before).elim
    | south => have d := can.1; seat51

/-- The two-round stable rule applies at the actually played
lower50 near seat when L-g=7 or 8, not just a synthetic rectangle. -/
theorem rootNear51 (l g : ℕ) (even : l%2=0) (pos : 1≤g)
    (room : g+7≤l) (short : l≤g+8) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1+(g+1)) 4
      (ns51 (l:ℤ) g (-1,-2)) (ns51 (l:ℤ) g (4,-1)) (ns51 (l:ℤ) g (0,0)) ∧
    ¬Win (2*l+1) (remain50 (l:ℤ) g+1)
      (ns51 (l:ℤ) g (-1,-2)) (ns51 (l:ℤ) g (4,-1)) (ns51 (l:ℤ) g (0,0)) := by
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have p := march50 (n:=2*l+1) (i:=g+1) board (by omega)
  have go : WMove (2*l+1) (wMarch50 (l:ℤ) (g+1)) (checkQ43 (l:ℤ)) (bMarch50 (l:ℤ) (g+1))
      (wMarch50 (l:ℤ) (g+1)) (ns51 (l:ℤ) g (4,-1)) := by
    right
    refine ⟨rfl,by seat51,by seat51,
      by seat51,(1,-1),by decide,g+3,by omega,by seat51,?_⟩
    intro i lo hi hit
    rcases hit with h|h <;> seat51
  have rr : BMove (2*l+1) (wMarch50 (l:ℤ) (g+1)) (ns51 (l:ℤ) g (4,-1))
      (bMarch50 (l:ℤ) (g+1)) (ns51 (l:ℤ) g (0,0)) :=
    ⟨by seat51,by seat51,by seat51,
      by seat51,Or.inr (centre_not_attacked (by seat51))⟩
  have r := appendRoot50 (namedPrefix50 l (by omega) even) (p.queen go (by seat51) rr (by seat51))
  have w : wMarch50 (l:ℤ) (g+1)=ns51 (l:ℤ) g (-1,-2) := by seat51
  have clk : (remain50 (l:ℤ) g+1)=(remain50 (l:ℤ) g-1)+2 := by unfold remain50;omega
  refine ⟨by simpa only [w] using r,?_⟩
  rw [clk]
  exact nearKernel51 board pos (by omega) (by unfold remain50;omega)


/-- Eliminate the indicated White queen move at its ORIGINAL
predecessor. This uses the exact black reply that the frozen
kernel selected, not a hypothetical different sector. -/
theorem soloQueenNoShort51 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+7≤L) (short : L≤(g:ℤ)+8) :
    ∃ f, BMove n (wMarch50 L (g+1)) (soloQ50 L g) (bMarch50 L (g+1)) f ∧
      ¬Win n (remain50 L g+1) (wMarch50 L (g+1)) (soloQ50 L g) f := by
  have W : wMarch50 L (g+1)=ns51 L g (-1,-2) := by seat51
  have Q : soloQ50 L g=ns51 L g (4,-1) := by simp only [soloQ50];seat51
  have B : bMarch50 L (g+1)=ns51 L g (1,-1) := by seat51
  have clk : remain50 L g+1=(remain50 L g-1)+2 := by unfold remain50;omega
  refine ⟨ns51 L g (0,0),?_,?_⟩
  · rw [W,Q,B]
    exact ⟨by seat51,by seat51,by seat51,by seat51,Or.inr (centre_not_attacked (by seat51))⟩
  · rw [W,Q,clk]
    exact nearKernel51 board pos room (by unfold remain50;omega)

#print axioms soloQueenNoShort51

#print axioms northThenClose51
#print axioms nearKernel51
#print axioms rootNear51
end OMA.S_oeis_a225551.SolLower51
