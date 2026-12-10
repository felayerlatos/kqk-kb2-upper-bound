import L53Clock

namespace OMA.S_oeis_a225551.SolLower54
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53
open private sealSouth52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

local macro "geo54" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

/-- Use the true distances, not a bound on the full opening clock. -/
def RailCard54 (r : ℤ) (q : P45) : Prop :=
  q=(-1,6-r) ∨ q=(-1,4) ∨ q=(-1,r+2)

def RailClear54 (L : ℤ) (g : ℕ) (q : P45) : Prop :=
  ¬DefenseLine q (sb52 L g (0,0)) ∧ ¬DefenseLine q (sb52 L g (0,1))

def HighClear54 (L : ℤ) (g : ℕ) (q : P45) : Prop :=
  ¬DefenseLine q (sb52 L g (0,2)) ∧
  ¬DefenseLine q (sb52 L g (1,0)) ∧ ¬DefenseLine q (sb52 L g (1,1))

/-- Both sites on the central file lie outside this King's
neighborhood. A White queen relocation is allowed if the
required file clearances still hold after it. -/
def RailGuard54 (L : ℤ) (g : ℕ) (w : P45) : Prop :=
  w.1≤(sb52 L g (-2,0)).1 ∨ (sb52 L g (2,0)).1≤w.1 ∨
    w.2≤(sb52 L g (0,-2)).2 ∨ (sb52 L g (0,3)).2≤w.2

theorem cardClear54 {L : ℤ} {g : ℕ} {q : P45}
    (wide : (g:ℤ)+9≤L) (card : RailCard54 (L-(g:ℤ)) q) :
    RailClear54 L g (sb52 L g q) ∧ HighClear54 L g (sb52 L g q) := by
  unfold RailClear54 HighClear54
  rcases card with h|h|h <;> subst q <;> geo54

theorem neutralRail54 {n g : ℕ} {L h : ℤ} {U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1) (clr : RailClear54 L g Q) (ok : RailGuard54 L g U) :
    BMove n U Q (sb52 L g (0,h)) (sb52 L g (0,1-h)) ∧ sb52 L g (0,1-h)≠Q := by
  have off : ¬DefenseLine Q (sb52 L g (0,1-h)) := by
    have next : 1-h=0 ∨ 1-h=1 := by omega
    rcases next with e|e
    · rw [e];exact clr.1
    · rw [e];exact clr.2
  have notQ : sb52 L g (0,1-h)≠Q := by intro e;apply off;rw [e];geo54
  have dx : (sb52 L g (0,1-h)).1=(sb52 L g (0,0)).1 := by geo54
  have clearW : ¬KAdj (sb52 L g (0,1-h)) U := by unfold RailGuard54 at ok;geo54
  have sep : sb52 L g (0,1-h)≠U := by unfold RailGuard54 at ok;geo54
  exact ⟨⟨by geo54,by geo54,sep,clearW,Or.inr (centre_not_attacked off)⟩,notQ⟩

theorem neutralClock54 {n g : ℕ} {L h : ℤ} {U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1) (clr : RailClear54 L g Q) (ok : RailGuard54 L g U) :
    let f := sb52 L g (0,1-h)
    BMove n U Q (sb52 L g (0,h)) f ∧ f≠Q ∧
    sideDist42 n .east f=L-(g:ℤ)-3 ∧
    sideDist42 n .south f=L-(g:ℤ)-5+(1-h) := by
  obtain ⟨m,ne⟩ := neutralRail54 bd wide h0 h1 clr ok
  exact ⟨m,ne,by geo54,by geo54⟩

/-- An iterative exit requiring only black time to every edge. -/
theorem railDepthDone54 {n g k : ℕ} {L h : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1) (clock : (k:ℤ)≤L-(g:ℤ)-5+h)
    (st : Start n w q (sb52 L g (0,h))) :
    ¬Win n k w q (sb52 L g (0,h)) := by
  intro wns
  obtain ⟨a,can⟩ := hasFace52 (by omega : 2≤n) st wns
  have d := can.1.1
  cases a <;> geo54

private theorem highSInner54 {n g j : ℕ} {L : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (hj : (j:ℤ)=L-(g:ℤ)-5)
    (dy : sideDist42 n .south w=(j:ℤ)+2)
    (clear : ¬DefenseLine q (sb52 L g (1,1)))
    (st : Start n w q (sb52 L g (1,0))) (only : SoleSouth52 n (j+1) w q (sb52 L g (1,0))) :
    ¬Win n (j+1) w q (sb52 L g (1,0)) := by
  have nn : 2≤n := by omega
  apply tightSouth53 nn st only dy (by simp [Edge,sb52,loc45];omega)
  intro U m d
  obtain ⟨_,_,_,sep⟩ := kingAhead53 m (by intro e;rw [e] at d;omega)
  have r : BMove n U q (sb52 L g (1,0)) (sb52 L g (1,1)) :=
    ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked clear)⟩
  exact southCut53 nn st only m r (Or.inl (by geo54))

private theorem highSLow54 {n g j : ℕ} {L : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (hj : (j:ℤ)=L-(g:ℤ)-5)
    (dy : sideDist42 n .south w=(j:ℤ)+3)
    (clear : HighClear54 L g q)
    (st : Start n w q (sb52 L g (0,0))) (only : SoleSouth52 n (j+2) w q (sb52 L g (0,0))) :
    ¬Win n (j+2) w q (sb52 L g (0,0)) := by
  have nn : 2≤n := by omega
  apply tightSouth53 (k:=j+1) nn st only (by push_cast;omega) (by simp [Edge,sb52,loc45];omega)
  intro U m d
  have y : sideDist42 n .south U=(j:ℤ)+2 := by push_cast at d;omega
  have r : BMove n U q (sb52 L g (0,0)) (sb52 L g (1,0)) :=
    ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked clear.2.1)⟩
  exact southTail53 st only m r (highSInner54 bd wide hj y clear.2.2)

private theorem highSUpper54 {n g j : ℕ} {L : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (hj : (j:ℤ)=L-(g:ℤ)-5)
    (dy : sideDist42 n .south w=(j:ℤ)+3)
    (clear : HighClear54 L g q)
    (st : Start n w q (sb52 L g (0,1))) (only : SoleSouth52 n (j+2) w q (sb52 L g (0,1))) :
    ¬Win n (j+2) w q (sb52 L g (0,1)) := by
  have nn : 2≤n := by omega
  apply tightSouth53 (k:=j+1) nn st only (by push_cast;omega) (by simp [Edge,sb52,loc45];omega)
  intro U m d
  obtain ⟨_,_,_,sep⟩ := kingAhead53 m (by intro e;rw [e] at d;push_cast at d;omega)
  have y : sideDist42 n .south U=(j:ℤ)+2 := by push_cast at d;omega
  have r : BMove n U q (sb52 L g (0,1)) (sb52 L g (0,2)) :=
    ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked clear.1)⟩
  exact southCut53 nn st only m r (Or.inl (by push_cast;geo54))

/-- General exit for either parity of the file relay. East
cannot keep up with the black King. If South remains live,
the high White King must take every South approach step;
the same continuation closes it without changing the
chosen Black line or assuming a final mating direction. -/
theorem relayHigh54 {n g k : ℕ} {L h : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1)
    (clock : (k:ℤ)≤L-(g:ℤ)-3)
    (high : (sb52 L g (0,3)).2≤w.2) (clear : HighClear54 L g q)
    (st : Start n w q (sb52 L g (0,h))) :
    ¬Win n k w q (sb52 L g (0,h)) := by
  have nn : 2≤n := by omega
  have sole : SoleSouth52 n k w q (sb52 L g (0,h)) := by
    intro a can
    have bdB := can.1.1
    cases a
    · exfalso;geo54
    · exfalso;geo54
    · rfl
    · exfalso;geo54
  by_cases late : (k:ℤ)+1<sideDist42 n .south w
  · exact sealSouth52 nn st sole (Or.inr late)
  have k2 : 2≤k := by simp [sideDist42,sb52,loc45] at high late;omega
  let j := k-2
  have eq : k=j+2 := by dsimp [j];omega
  have jq : (j:ℤ)=L-(g:ℤ)-5 := by
    have j' : (k:ℤ)=(j:ℤ)+2 := by exact_mod_cast eq
    simp [sideDist42,sb52,loc45] at high late
    omega
  have qy : sideDist42 n .south w=(j:ℤ)+3 := by geo54
  rw [eq] at sole ⊢
  have parity : h=0 ∨ h=1 := by omega
  rcases parity with p|p
  · subst h
    exact highSLow54 bd wide jq qy clear st sole
  · subst h
    exact highSUpper54 bd wide jq qy clear st sole

#print axioms neutralClock54
#print axioms railDepthDone54
#print axioms relayHigh54
end OMA.S_oeis_a225551.SolLower54
