import L54Quota

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
open private sbLine52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

local macro "geo55" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

theorem window55 (L g s : ℤ) :
    ((3*L-g-1)-(L+g+9+s))-(L-g-3)=L-g-7-s := by omega

theorem earlyUnbounded55 (M : ℕ) :
    ∃ l : ℕ, l%2=0 ∧ 10≤l ∧
      RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+5) 7
        (sb52 (l:ℤ) 1 (-1,3)) (sb52 (l:ℤ) 1 (-1,4)) (sb52 (l:ℤ) 1 (0,0)) ∧
      (M:ℤ)< (2*((l:ℤ)-1)-12)-((l:ℤ)-1-3) := by
  let l := 2*(M+6)
  have even : l%2=0 := by dsimp [l];omega
  have room : 1+9≤l := by dsimp [l];omega
  have shape : RailCard54 ((l:ℤ)-1) (-1,4) := Or.inr (Or.inl rfl)
  obtain ⟨root,_,_⟩ := rootEarlyClock54 l 1 even (by decide) room shape
  exact ⟨l,even,room,root,by dsimp [l];omega⟩

def AboveOrBelow55 (z : ℤ) : Prop := z≤ -2 ∨ 2≤z

theorem localBoth55 {c : ℤ} {q : P45} (first : DefenseLine q (c,0)) (second : DefenseLine q (c,1)) :
    q.1=c ∨ ((q.1=c-1 ∨ q.1=c+1) ∧ (q.2=0 ∨ q.2=1)) := by geo55

/-- A queen which reseals the current file is answered by one
westward step on the same rank. There is a second static place
beside the new seat, on the side opposite the queen's height.
The next White move may destroy that pair again. -/
theorem westSeats55 {n g : ℕ} {L c h z : ℤ}
    (bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+9≤L)
    (xmin : - (L-(g:ℤ))≤c) (xmax : c≤0)
    (h0 : 0≤h) (h1 : h≤1) (band : AboveOrBelow55 z) :
    let W := sb52 L g (-1,3)
    let Q := sb52 L g (c,z)
    let F := sb52 L g (c-1,0)
    BMove n W Q (sb52 L g (c,h)) F ∧ F≠Q ∧
    (∃ a : ℤ, (a=-1 ∨ a=1) ∧ BMove n W Q F (sb52 L g (c-1,a))) ∧
    sideDist42 n .east F=sideDist42 n .east (sb52 L g (c,h))+1 ∧
    sideDist42 n .south F=sideDist42 n .south (sb52 L g (c,0)) := by
  dsimp only
  have off : ¬DefenseLine (sb52 L g (c,z)) (sb52 L g (c-1,0)) := by unfold AboveOrBelow55 at band;geo55
  refine ⟨⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked off)⟩,by geo55,?_,by geo55,by geo55⟩
  rcases band with low|high
  · exact ⟨1,Or.inr rfl,
      ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩⟩
  · exact ⟨-1,Or.inl rfl,
      ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩⟩

/-- Complete classification of White queen moves which cover
both reference sites on the active file: a capture, or the
westward rule with no South loss at height zero. -/
theorem answerTwin55 {n g : ℕ} {L c : ℤ} {Q : P45}
    (bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+9≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤0)
    (on : OnBoard n Q) (ne : Q≠sb52 L g (c,0))
    (a : DefenseLine Q (sb52 L g (c,0))) (b : DefenseLine Q (sb52 L g (c,1))) :
    BMove n (sb52 L g (-1,3)) Q (sb52 L g (c,0)) Q ∨
      ∃ z : ℤ, Q=sb52 L g (c,z) ∧ AboveOrBelow55 z ∧
        BMove n (sb52 L g (-1,3)) Q (sb52 L g (c,0)) (sb52 L g (c-1,0)) := by
  let q := coord53 L g Q
  have atQ : sb52 L g q=Q := coordPlace53 L g Q
  have first := (sbLine52 L g q (c,0)).1 (by rw [atQ];exact a)
  have second := (sbLine52 L g q (c,1)).1 (by rw [atQ];exact b)
  have no : q≠(c,0) := by intro e;exact ne (by rw [←atQ,e])
  rw [←atQ] at on ⊢
  rcases localBoth55 first second with x|near
  · by_cases far : AboveOrBelow55 q.2
    · have e : q=(c,q.2) := Prod.ext x rfl
      refine Or.inr ⟨q.2,congrArg (sb52 L g) e,far,?_⟩
      rw [e]
      exact (westSeats55 bd r xmin xmax (h:=0) (by decide) (by decide) far).1
    · left
      unfold AboveOrBelow55 at far
      exact ⟨on,by geo55,by geo55,by geo55,Or.inl rfl⟩
  · left
    exact ⟨on,by geo55,by geo55,by geo55,Or.inl rfl⟩

#print axioms window55
#print axioms earlyUnbounded55
#print axioms westSeats55
#print axioms answerTwin55
end OMA.S_oeis_a225551.SolLower55
