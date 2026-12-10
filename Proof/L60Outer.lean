import L59Bridge

namespace OMA.S_oeis_a225551.SolLower60
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57 SolLower58 SolLower59
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1350000

def WestSeats60 (x y : ℤ) (f : P45) : Prop :=
  f=(x-1,y-1) ∨ f=(x-1,y) ∨ f=(x-1,y+1) ∨ f=(x,y-1) ∨ f=(x,y+1)

local macro "geo60" : tactic =>
  `(tactic| (simp [WestSeats60,sb52,loc45,OnBoard,KAdj,DefenseLine,Edge,work58,
    sideDist42,Face52,Eligible42,Prod.ext_iff,abs_le] at * <;> omega))

private theorem rayAllWest60 {q : P45} {x y : ℤ}
    (h : ∀ f, WestSeats60 x y f → DefenseLine q f) :
    q=(x-1,y) ∨ q=(x,y) := by
  have a := h (x-1,y-1) (Or.inl rfl)
  have b := h (x-1,y) (Or.inr (Or.inl rfl))
  have c := h (x-1,y+1) (Or.inr (Or.inr (Or.inl rfl)))
  have d := h (x,y-1) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have e := h (x,y+1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  by_cases col : q.1=x-1
  · left;geo60
  · have row : q.2=y ∧ (q.1=x-2 ∨ q.1=x) := by
      clear h d e
      geo60
    have no : q.1≠x-2 := by intro a;geo60
    right;geo60

/-- Any Queen relocation can be answered on the western
five cells, if White's King is above and east of the file.
If all five sites lie on her rays, one is the capturable
Queen herself (or the forbidden old Black square). -/
theorem queenWestShield60 {n : ℕ} {x y : ℤ} {Q : P45}
    (room : ∀ f, WestSeats60 x y f → OnBoard n f)
    (different : Q≠(x,y)) :
    ∃ f, BMove n (x+1,y+3) Q (x,y) f ∧ f.1≤x := by
  by_cases near : WestSeats60 x y Q
  · exact ⟨Q,⟨room Q near,by geo60,by geo60,by geo60,Or.inl rfl⟩,by geo60⟩
  · have near' : ∃ f, WestSeats60 x y f ∧ ¬DefenseLine Q f := by
      by_contra! no
      rcases rayAllWest60 no with p|p
      · exact near (Or.inr (Or.inl p))
      · exact different p
    obtain ⟨f,h,off⟩ := near'
    exact ⟨f,⟨room f h,by geo60,by geo60,by geo60,Or.inr (centre_not_attacked off)⟩,by geo60⟩

/-- At the real predecessor clock, keeping the black file
or stepping west cannot renew the East candidate; West and
North are already too far in the specified width band. -/
theorem predecessorWest60 {n g k : ℕ} {L : ℤ} {U Q f : P45}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L)
    (under : L-(g:ℤ)≤19) (left : L-(g:ℤ)≤2*(g:ℤ)+16)
    (time : (k:ℤ)+1=2*(L-(g:ℤ))-17)
    (m : WMove n (sb52 L g (-3,1)) (sb52 L g (-2,1)) (sb52 L g (-4,-2)) U Q)
    (rep : BMove n U Q (sb52 L g (-4,-2)) f)
    (west : f.1≤(sb52 L g (-4,-2)).1) :
    SoleSouth52 n k U Q f := by
  intro a live
  have prev := faceBack52 m rep live
  have x1 := live.1.1
  have x2 := prev.1.1
  cases a <;> geo60

/-- All continuing White moves one block earlier than the
named recovered entry have a same-line response preserving
South work. The only King step for which this proof does
not discard East immediately is the original follow to
the matching file. No finite-clock win claim is hidden
in the returned state class. -/
theorem afterOuterFollow60 {n g k : ℕ} {L : ℤ} {U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L)
    (under : L-(g:ℤ)≤19) (left : L-(g:ℤ)≤2*(g:ℤ)+16)
    (time : (k:ℤ)+1=2*(L-(g:ℤ))-17)
    (m : WMove n (sb52 L g (-3,1)) (sb52 L g (-2,1)) (sb52 L g (-4,-2)) U Q) :
    ∃ f, BMove n U Q (sb52 L g (-4,-2)) f ∧
      ((5:ℤ)≤work58 n k .south U f) ∧
      (SoleSouth52 n k U Q f ∨
         U=sb52 L g (-4,0) ∧ Q=sb52 L g (-2,1) ∧ f=sb52 L g (-3,-2)) := by
  rcases m with king|queen
  · have same := king.1
    have hop := king.2.2.1
    subst Q
    by_cases follow : U=sb52 L g (-4,0)
    · subst U
      let f := sb52 L g (-3,-2)
      have r : BMove n (sb52 L g (-4,0)) (sb52 L g (-2,1)) (sb52 L g (-4,-2)) f := by
        dsimp [f]
        exact ⟨by geo60,by geo60,by geo60,by geo60,Or.inr (centre_not_attacked (by geo60))⟩
      exact ⟨f,r,by dsimp [f];geo60,Or.inr ⟨rfl,rfl,rfl⟩⟩
    · let f := sb52 L g (-5,-1)
      have away : ¬KAdj f U := by
        intro a
        apply follow
        dsimp [f] at *
        geo60
      have r : BMove n U (sb52 L g (-2,1)) (sb52 L g (-4,-2)) f := by
        dsimp [f]
        exact ⟨by geo60,by geo60,by geo60,away,Or.inr (centre_not_attacked (by geo60))⟩
      exact ⟨f,r,by dsimp [f];geo60,Or.inl (predecessorWest60 bd wi under left time (Or.inl king) r
        (by dsimp [f];geo60))⟩
  · have same := queen.1
    subst U
    let B := sb52 L g (-4,-2)
    let x := B.1
    let y := B.2
    have wE : sb52 L g (-3,1)=(x+1,y+3) := by dsimp [x,y,B];geo60
    have bE : B=(x,y) := rfl
    have room : ∀ f, WestSeats60 x y f → OnBoard n f := by
      intro f h
      dsimp [x,y,B] at *
      geo60
    obtain ⟨f,rep,hf⟩ := queenWestShield60 room (by
      rw [←bE]
      exact queen.2.2.2.1)
    rw [←wE,←bE] at rep
    have mv : WMove n (sb52 L g (-3,1)) (sb52 L g (-2,1)) B (sb52 L g (-3,1)) Q := Or.inr queen
    have delta := queenPays58 (s:=.south) (k:=(k:ℤ)+1) mv rep
    have work : (5:ℤ)≤work58 n k .south (sb52 L g (-3,1)) f := by
      dsimp [B] at delta
      simp [work58,sideDist42,sb52,loc45] at delta ⊢
      omega
    exact ⟨f,rep,work,Or.inl (predecessorWest60 bd wi under left time mv rep hf)⟩

/-- The predecessor is attached to the stipulated original
root line, from the first King pursuit and the outside
answer. Its clock is two turns earlier than rootRecover57. -/
theorem rootFirstOuter60 (l g : ℕ) (even : l%2=0) (gp : 1≤g) (wide : g+13≤l) :
    let L : ℤ := l
    let n := 2*l+1
    let w := sb52 L g (-3,1)
    let q := sb52 L g (-2,1)
    let b := sb52 L g (-4,-2)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+6) 10 w q b ∧ Start n w q b ∧
    (((l+g+16:ℕ):ℤ)+(2*(L-(g:ℤ))-17)=3*L-(g:ℤ)-1) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have rr : (g:ℤ)+10≤(l:ℤ) := by omega
  obtain ⟨base,st,_⟩ := contactRoot57 l g even gp (by omega)
  obtain ⟨m1,a⟩ := shortFirst57 bd rr
  have f1 := (a (sb52 (l:ℤ) g (-3,-1))).2 ⟨-1,Or.inl rfl,rfl⟩
  obtain ⟨m2,c⟩ := shortKing57 bd rr (s:= -1) (Or.inl rfl)
  have f2 := (c (sb52 (l:ℤ) g (-4,-2))).2 (Or.inr rfl)
  have no1 : sb52 (l:ℤ) g (-3,-1)≠sb52 (l:ℤ) g (-2,1) := by geo60
  have no2 : sb52 (l:ℤ) g (-4,-2)≠sb52 (l:ℤ) g (-2,1) := by geo60
  have fresh : sb52 (l:ℤ) g (-2,1)≠sb52 (l:ℤ) g (-1,2) := by geo60
  have p := (base.queen m1 fresh f1 no1).king m2 f2 no2
  have nxt := stepStart (stepStart st m1 f1 no1) m2 f2 no2
  exact ⟨p,nxt,by omega⟩

#print axioms queenWestShield60
#print axioms afterOuterFollow60
#print axioms rootFirstOuter60
end OMA.S_oeis_a225551.SolLower60
