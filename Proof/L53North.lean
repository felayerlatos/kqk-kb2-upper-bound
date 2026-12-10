import L52Reach

namespace OMA.S_oeis_a225551.SolLower53
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower51 SolLower52
open private southBack52 sealSouth52 insideReply52 sbLine52 from L52Break
open private reverseHop47 from L47Fan
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

def coord53 (L : ℤ) (g : ℕ) (p : P45) : P45 :=
  (p.1-(sb52 L g (0,0)).1,p.2-(sb52 L g (0,0)).2)

local macro "geo53" : tactic =>
  `(tactic| (simp [coord53,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

theorem coordPlace53 (L : ℤ) (g : ℕ) (q : P45) :
    sb52 L g (coord53 L g q)=q := by geo53

theorem rightWedge53 {x y : ℤ} {q : P45} (neq : q≠(x,y)) (far : ¬KAdj q (x,y)) :
    (¬DefenseLine q (x+1,y) ∨ ¬DefenseLine q (x,y+1) ∨ ¬DefenseLine q (x+1,y+1)) ∨
    q=(x+2,y+1) ∨ q=(x+1,y+2) := by
  let p : P45 := (x-q.1,q.2-y)
  have ne : p≠(0,0) := by dsimp [p];geo53
  have ap : ¬KAdj p (0,0) := by dsimp [p];geo53
  rcases upWedge49 ne ap with (a|b|c)|a|b
  · exact Or.inl (Or.inl (by dsimp [p] at a;geo53))
  · exact Or.inl (Or.inr (Or.inl (by dsimp [p] at b;geo53)))
  · exact Or.inl (Or.inr (Or.inr (by dsimp [p] at c;geo53)))
  · exact Or.inr (Or.inl (by dsimp [p] at a;geo53))
  · exact Or.inr (Or.inr (by dsimp [p] at b;geo53))

/-- The two adjacent ray intersections require the same tight
king approach after the switch to the lower-left seat. -/
private theorem westQuota53 {n g : ℕ} {L : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8)
    (shape : q=sb52 L g (2,2) ∨ q=sb52 L g (1,3))
    (st : Start n (sb52 L g (-2,2)) q (sb52 L g (-1,0)))
    (only : SoleSouth52 n 4 (sb52 L g (-2,2)) q (sb52 L g (-1,0))) :
    ¬Win n 4 (sb52 L g (-2,2)) q (sb52 L g (-1,0)) := by
  intro win
  have nn : 2≤n := by omega
  obtain ⟨U,Q,m,live,all⟩ := win
  have stop {f : P45} (r : BMove n U Q (sb52 L g (-1,0)) f)
      (d : (3:ℤ)≤sideDist42 n .south f ∨ (4:ℤ)<sideDist42 n .south U) : False := by
    obtain ⟨no,tail⟩ := all f r
    exact sealSouth52 nn (stepStart st m r no) (southBack52 only m r) d tail
  by_cases late : (4:ℤ)<sideDist42 n .south U
  · obtain ⟨f,r⟩ := insideReply52 st m (by simp [Edge,sb52,loc45];omega) live
    exact stop r (Or.inr late)
  rcases m with king|queen
  · have eq := king.1
    subst Q
    have hop := king.2.2.1
    have sep := king.2.2.2.2.2
    have u : U=sb52 L g (-3,1) := by geo53
    have of : ¬DefenseLine q (sb52 L g (0,1)) := by rcases shape with eq|eq <;> rw [eq] <;> geo53
    have rep : BMove n U q (sb52 L g (-1,0)) (sb52 L g (0,1)) :=
      ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked of)⟩
    exact stop rep (Or.inl (by geo53))
  · exact late (by rw [queen.1];geo53)

/-- At either north seat the next queen move is handled for
every absolute queen coordinate, not only a finite box of rays. -/
theorem northQueen53 {n g : ℕ} {L p : ℤ} {old V : P45}
    (bd : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8) (p0 : 0≤p) (p1 : p≤1)
    (st : Start n (sb52 L g (-2,2)) old (sb52 L g (p,1)))
    (only : SoleSouth52 n 5 (sb52 L g (-2,2)) old (sb52 L g (p,1)))
    (m : WMove n (sb52 L g (-2,2)) old (sb52 L g (p,1)) (sb52 L g (-2,2)) V)
    (on : OnBoard n V) (sep : V≠sb52 L g (p,1)) :
    ∃ f, BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) f ∧
      (f=V ∨ ¬Win n 4 (sb52 L g (-2,2)) V f) := by
  have nn : 2≤n := by omega
  let q := coord53 L g V
  have atQ : sb52 L g q=V := coordPlace53 L g V
  have neq : q≠(p,1) := by intro eq; exact sep (by rw [←atQ,eq])
  have off {a : P45} (h : ¬DefenseLine q a) : ¬DefenseLine V (sb52 L g a) := by
    rw [←atQ,sbLine52]
    exact h
  have done {f : P45}
      (legal : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) f)
      (cut : (4:ℤ)≤sideDist42 n .south f) :
      ∃ b, BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) b ∧
        (b=V ∨ ¬Win n 4 (sb52 L g (-2,2)) V b) := by
    by_cases capture : f=V
    · exact ⟨f,legal,Or.inl capture⟩
    exact ⟨f,legal,Or.inr (sealSouth52 nn (stepStart st m legal capture)
      (southBack52 only m legal) (Or.inl cut))⟩
  by_cases adj : KAdj V (sb52 L g (p,1))
  · by_cases er : (sb52 L g (0,0)).1≤V.1
    · exact ⟨V,⟨on,reverseHop47 adj,by geo53,by geo53,Or.inl rfl⟩,Or.inl rfl⟩
    have u : p=0 ∧ q.1= -1 ∧ 0≤q.2 ∧ q.2≤2 := by dsimp [q];geo53
    by_cases y : q.2=1
    · have h : ¬DefenseLine q (1,2) := by geo53
      have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (1,2)) :=
        ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off h))⟩
      exact done r (by geo53)
    · have h : ¬DefenseLine q (1,1) := by geo53
      have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (1,1)) :=
        ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off h))⟩
      exact done r (by geo53)
  have apart : ¬KAdj q (p,1) := by dsimp [q];geo53
  rcases rightWedge53 neq apart with (a|b|c)|a|b
  · have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (p+1,1)) :=
      ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off a))⟩
    exact done r (by geo53)
  · have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (p,1+1)) :=
      ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off b))⟩
    exact done r (by geo53)
  · have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (p+1,1+1)) :=
      ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off c))⟩
    exact done r (by geo53)
  · by_cases z : p=0
    · have s : V=sb52 L g (2,2) := by rw [←atQ,a,z] <;> rfl
      have h : ¬DefenseLine q (-1,0) := by rw [a,z];geo53
      have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (-1,0)) :=
        ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off h))⟩
      have nc : sb52 L g (-1,0)≠V := by rw [s];geo53
      exact ⟨_,r,Or.inr (westQuota53 bd r8 (Or.inl s) (stepStart st m r nc) (southBack52 only m r))⟩
    · have h : ¬DefenseLine q (0,1) := by rw [a];geo53
      have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (0,1)) :=
        ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off h))⟩
      exact done r (by geo53)
  · by_cases z : p=0
    · have s : V=sb52 L g (1,3) := by rw [←atQ,b,z] <;> rfl
      have h : ¬DefenseLine q (-1,0) := by rw [b,z];geo53
      have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (-1,0)) :=
        ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off h))⟩
      have nc : sb52 L g (-1,0)≠V := by rw [s];geo53
      exact ⟨_,r,Or.inr (westQuota53 bd r8 (Or.inr s) (stepStart st m r nc) (southBack52 only m r))⟩
    · have h : ¬DefenseLine q (0,2) := by rw [b];geo53
      have r : BMove n (sb52 L g (-2,2)) V (sb52 L g (p,1)) (sb52 L g (0,2)) :=
        ⟨by geo53,by geo53,by geo53,by geo53,Or.inr (centre_not_attacked (off h))⟩
      exact done r (by geo53)

#print axioms rightWedge53
#print axioms westQuota53
#print axioms northQueen53
end OMA.S_oeis_a225551.SolLower53
