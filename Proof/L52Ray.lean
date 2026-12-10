import L52Face

namespace OMA.S_oeis_a225551.SolLower52
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50 SolLower51
open private mateEdge from L6Ledger
open private northFan51 nsLine51 from L51Near
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

local macro "ray52" : tactic =>
  `(tactic| (simp [ns51,loc45,wMarch50,bMarch50,DefenseLine,KAdj,OnBoard,
    Prod.ext_iff,abs_le,sideDist42,Eligible42] at * <;> omega))

theorem slideRay52 {u : ℤ} {Q : P45} (outer : 4≤u)
    (came : DefenseLine (u,3-u) Q)
    (a : DefenseLine Q (-1,0)) (b : DefenseLine Q (-1,1)) :
    Q.1= -1 ∧ (Q.2≤ -1 ∨ 4≤Q.2) := by
  ray52

private theorem northOne52 {n g k : ℕ} {L : ℤ} {q : P45}
    (board : (n:ℤ)=2*L+1) (room : (g:ℤ)+7≤L)
    (clock : (k:ℤ)≤L-(g:ℤ)-1) (off : ¬DefenseLine q (ns51 L g (0,2)))
    (st : Start n (ns51 L g (-1,-2)) q (ns51 L g (0,1)))
    (only : ∀ a, Eligible42 n (k+1) (ns51 L g (-1,-2)) (ns51 L g (0,1)) a→a=.east) :
    ¬Win n (k+1) (ns51 L g (-1,-2)) q (ns51 L g (0,1)) := by
  intro win
  have nn : 2≤n := by omega
  obtain ⟨U,Q,m,live,all⟩ := win
  have stops {f : P45} (r : BMove n U Q (ns51 L g (0,1)) f)
      (depth : f.1≤(ns51 L g (0,1)).1) : False := by
    obtain ⟨no,tail⟩ := all _ r
    obtain ⟨a,can⟩ := hasEligible42 nn (stepStart st m r no) tail
    have e := only a (eligibleBack42 m r can)
    subst a
    have z := can.1
    ray52
  rcases m with king|queen
  · have eq := king.1
    subst Q
    have hop := king.2.2.1
    have r : BMove n U q (ns51 L g (0,1)) (ns51 L g (0,2)) :=
      ⟨by ray52,by ray52,by ray52,by ray52,Or.inr (centre_not_attacked off)⟩
    exact stops r rfl.le
  · have eq := queen.1
    subst U
    have mv : WMove n (ns51 L g (-1,-2)) q (ns51 L g (0,1)) (ns51 L g (-1,-2)) Q := Or.inr queen
    by_cases on : sideDist42 n .east Q=0
    · have can : ∃ f, BMove n (ns51 L g (-1,-2)) Q (ns51 L g (0,1)) f := by
        rcases live with check|more
        · by_contra! no
          have none : ¬∃ f, BMove n (ns51 L g (-1,-2)) Q (ns51 L g (0,1)) f := fun ⟨f,h⟩=>no f h
          exact mateEdge st mv check none (by simp [Edge,ns51,loc45]; omega)
        · exact more
      obtain ⟨f,r⟩ := can
      obtain ⟨no,tail⟩ := all f r
      exact fixedFaceClass52 nn st only (by ray52) on mv r no tail
    · obtain ⟨f,r,e⟩ := northFan51 board room queen.2.1 queen.2.2.2.1
      rcases e with cap|d
      · exact ((all f r).1 cap).elim
      · exact stops r d

/-- The two-round near gate of lower51 is stable along an entire
outer queen ray, not merely for the original Q offset (4,-1).
The very tight last west-king support case explicitly uses Face52
for a new queen move onto the sole remaining live East face. -/
theorem outerGate52 {n g k : ℕ} {L u : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+7≤L) (clock : (k:ℤ)≤L-(g:ℤ)-1)
    (outer : 4≤u) (cap : u≤L-(g:ℤ)-1) :
    ¬Win n (k+2) (ns51 L g (-1,-2)) (ns51 L g (u,3-u)) (ns51 L g (0,0)) := by
  intro win
  have st : Start n (ns51 L g (-1,-2)) (ns51 L g (u,3-u)) (ns51 L g (0,0)) :=
    ⟨by ray52,by ray52,by ray52,by ray52,by ray52,by ray52,by ray52,
      centre_not_attacked (by ray52)⟩
  obtain ⟨U,V,m,_,all⟩ := win
  have nn : 2≤n := by omega
  have neverN : ¬Eligible42 n (k+2) (ns51 L g (-1,-2)) (ns51 L g (0,0)) .north := by ray52
  have neverW : ¬Eligible42 n (k+2) (ns51 L g (-1,-2)) (ns51 L g (0,0)) .west := by ray52
  have stops {f : P45} (rep : BMove n U V (ns51 L g (0,0)) f)
      (east : f.1≤(ns51 L g (-1,0)).1) (south : (ns51 L g (0,0)).2≤f.2) : False := by
    obtain ⟨no,tail⟩ := all f rep
    obtain ⟨a,can⟩ := hasEligible42 nn (stepStart st m rep no) tail
    have before := eligibleBack42 m rep can
    cases a with
    | north => exact neverN before
    | west => exact neverW before
    | east => have d := can.1; ray52
    | south => have d := can.1; ray52
  rcases m with king|queen
  · have e := king.1
    subst V
    have move := king.2.2.1
    have rep : BMove n U (ns51 L g (u,3-u)) (ns51 L g (0,0)) (ns51 L g (-1,1)) :=
      ⟨by ray52,by ray52,by ray52,by ray52,Or.inr (centre_not_attacked (by ray52))⟩
    exact stops rep (by ray52) (by ray52)
  · have e := queen.1
    subst U
    by_cases a : ¬DefenseLine V (ns51 L g (-1,0))
    · have rep : BMove n (ns51 L g (-1,-2)) V (ns51 L g (0,0)) (ns51 L g (-1,0)) :=
        ⟨by ray52,by ray52,by ray52,by ray52,Or.inr (centre_not_attacked a)⟩
      exact stops rep (by ray52) (by ray52)
    by_cases b : ¬DefenseLine V (ns51 L g (-1,1))
    · have rep : BMove n (ns51 L g (-1,-2)) V (ns51 L g (0,0)) (ns51 L g (-1,1)) :=
        ⟨by ray52,by ray52,by ray52,by ray52,Or.inr (centre_not_attacked b)⟩
      exact stops rep (by ray52) (by ray52)
    let B := ns51 L g (0,0)
    let q : P45 := (V.1-B.1,V.2-B.2)
    have atQ : ns51 L g q=V := by dsimp [q,B]; ray52
    have old := reachLine51 queen.2.2.2.2
    have ray := (nsLine51 L g (u,3-u) q).1 (by rw [atQ]; exact old)
    have l := (nsLine51 L g q (-1,0)).1 (by rw [atQ]; exact Classical.not_not.1 a)
    have h := (nsLine51 L g q (-1,1)).1 (by rw [atQ]; exact Classical.not_not.1 b)
    have shape := slideRay52 outer ray l h
    have northOff : ¬DefenseLine V (ns51 L g (0,1)) := by
      rw [←atQ,nsLine51]; ray52
    have nextOff : ¬DefenseLine V (ns51 L g (0,2)) := by
      rw [←atQ,nsLine51]; ray52
    have r : BMove n (ns51 L g (-1,-2)) V (ns51 L g (0,0)) (ns51 L g (0,1)) :=
      ⟨by ray52,by ray52,by ray52,by ray52,Or.inr (centre_not_attacked northOff)⟩
    obtain ⟨no,tail⟩ := all _ r
    apply northOne52 board room clock nextOff (stepStart st (Or.inr queen) r no) ?_ tail
    intro a can
    have before := eligibleBack42 (Or.inr queen) r can
    cases a with
    | east => rfl
    | north => exact (neverN before).elim
    | west => exact (neverW before).elim
    | south => have d := can.1; ray52

/-- Actual named prefix, all legally fitting outer ray landings,
and one simultaneous real reply refuting each specified move.
No historical charge or net invariant is a hypothesis. -/
theorem rootOuterClass52 (l g : ℕ) (even : l%2=0) (pos : 1≤g)
    (room : g+7≤l) (short : l≤g+8) {u : ℤ} (outer : 4≤u) (cap : u≤(l:ℤ)-(g:ℤ)-1) :
    let L : ℤ := l
    let n := 2*l+1
    let w := wMarch50 L (g+1)
    let b := bMarch50 L (g+1)
    let Q := ns51 L g (u,3-u)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+1+(g+1)) 3 w (checkQ43 L) b ∧
    WMove n w (checkQ43 L) b w Q ∧
    BMove n w Q b (ns51 L g (0,0)) ∧
    ¬Win n (remain50 L g+1) w Q (ns51 L g (0,0)) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have p := appendRoot50 (namedPrefix50 l (by omega) even) (march50 (i:=g+1) bd (by omega))
  have W : wMarch50 (l:ℤ) (g+1)=ns51 (l:ℤ) g (-1,-2) := by ray52
  have B : bMarch50 (l:ℤ) (g+1)=ns51 (l:ℤ) g (1,-1) := by ray52
  refine ⟨p,?_,?_,?_⟩
  · right
    refine ⟨rfl,by ray52,by ray52,by ray52,(1,-1),by decide,((g:ℤ)+u-1).toNat,
      by omega,by ray52,?_⟩
    intro i lo hi hit
    rcases hit with hit|hit <;> ray52
  · rw [W,B]
    exact ⟨by ray52,by ray52,by ray52,by ray52,Or.inr (centre_not_attacked (by ray52))⟩
  · have clk : (remain50 (l:ℤ) g+1)=(remain50 (l:ℤ) g-1)+2 := by unfold remain50;omega
    rw [W,clk]
    exact outerGate52 bd pos (by omega) (by unfold remain50;omega) outer cap

#print axioms slideRay52
#print axioms northOne52
#print axioms outerGate52
#print axioms rootOuterClass52
end OMA.S_oeis_a225551.SolLower52
