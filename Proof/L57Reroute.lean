import L57Vane
import L57Clash

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000

local macro "geo57" : tactic =>
  `(tactic| (simp [cell57,Vane57,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

/-- A recovery is chosen before White announces the next
Queen move. The same re-sealing queen is now answered by
crossing the file without losing another South rank.
This does not assume that White has chosen a mating edge. -/
theorem avoidRatchet57 {n g : ℕ} {L c s y : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (cOK : -4≤c ∧ c≤ -2) (dir : s= -1 ∨ s=1)
    (hi : y≤0) (lo : 5-(L-(g:ℤ))+2≤y) :
    let Q := sb52 L g (c,y+1)
    let w := sb52 L g (c+s,y+1)
    let b := sb52 L g (c+s,y-1)
    let edge := sb52 L g (c+2*s,y-2)
    let w2 := sb52 L g (c+2*s,y)
    let b2 := sb52 L g (c+s,y-2)
    let Q2 := sb52 L g (c+2*s,y-1)
    let b3 := sb52 L g (c,y-2)
    BMove n w Q b edge ∧ WMove n w Q edge w2 Q ∧ BMove n w2 Q edge b2 ∧
    WMove n w2 Q b2 w2 Q2 ∧ BMove n w2 Q2 b2 b3 ∧
    b3=cell57 Q2 (-s) 2 (-1) ∧ Vane57 Q2 (-s) b3 := by
  dsimp only
  have m1 : BMove n (sb52 L g (c+s,y+1)) (sb52 L g (c,y+1)) (sb52 L g (c+s,y-1))
    (sb52 L g (c+2*s,y-2)) := by
    rcases dir with rfl|rfl <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have m2 : WMove n (sb52 L g (c+s,y+1)) (sb52 L g (c,y+1)) (sb52 L g (c+2*s,y-2))
       (sb52 L g (c+2*s,y)) (sb52 L g (c,y+1)) := by
    rcases dir with rfl|rfl <;>
      exact Or.inl ⟨rfl,by geo57,by geo57,by geo57,by geo57,by geo57⟩
  have r2 : BMove n (sb52 L g (c+2*s,y)) (sb52 L g (c,y+1)) (sb52 L g (c+2*s,y-2))
        (sb52 L g (c+s,y-2)) := by
    rcases dir with rfl|rfl <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have m3 : WMove n (sb52 L g (c+2*s,y)) (sb52 L g (c,y+1)) (sb52 L g (c+s,y-2))
       (sb52 L g (c+2*s,y)) (sb52 L g (c+2*s,y-1)) := by
    rcases dir with rfl|rfl
    · refine Or.inr ⟨rfl,by geo57,by geo57,by geo57,(-1,-1),by decide,2,by decide,by geo57,?_⟩
      intro i lo hi bad
      rcases bad with e|e <;> geo57
    · refine Or.inr ⟨rfl,by geo57,by geo57,by geo57,(1,-1),by decide,2,by decide,by geo57,?_⟩
      intro i lo hi bad
      rcases bad with e|e <;> geo57
  have r3 : BMove n (sb52 L g (c+2*s,y)) (sb52 L g (c+2*s,y-1)) (sb52 L g (c+s,y-2))
       (sb52 L g (c,y-2)) := by
    rcases dir with rfl|rfl <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have cell : sb52 L g (c,y-2)=cell57 (sb52 L g (c+2*s,y-1)) (-s) 2 (-1) := by
    rcases dir with rfl|rfl <;> geo57
  exact ⟨m1,m2,r2,m3,r3,cell,Or.inr (Or.inr (Or.inr (Or.inl cell)))⟩

def payLane57 (q : P45) (s : ℤ) (j : ℕ) : P45 :=
  cell57 q s (2+(j%2:ℕ)) (-1)
def tempoGuard57 (q : P45) (s : ℤ) (j : ℕ) (w : P45) : Prop :=
  w.2=q.2+1-(j:ℤ) ∧ (j=0 → w.1=q.1) ∧
  (j=1 → s*(w.1-q.1)≤ -1) ∧ ((j=2 ∨ j=3) → s*(w.1-q.1)≤0)

private theorem laneSide57 {n j : ℕ} {q w u : P45} {s : ℤ}
    (ds : s= -1 ∨ s=1) (h : tempoGuard57 q s j w)
    (m : WMove n w q (payLane57 q s j) u q) (dy : u.2+1=w.2) :
    tempoGuard57 q s (j+1) u ∧
    u≠payLane57 q s (j+1) ∧ ¬KAdj (payLane57 q s (j+1)) u := by
  have chg : u≠w := by intro e;rw [e] at dy;omega
  obtain ⟨_,hop,ne,sep⟩ := kingAhead53 m chg
  have offQ : u≠q := by
    rcases m with hk|kq
    · exact hk.2.2.2.1
    · exact (chg kq.1).elim
  have small : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ 4≤j := by omega
  rcases small with rfl|rfl|rfl|rfl|hj <;>
    rcases ds with rfl|rfl <;>
    simp [tempoGuard57,payLane57,cell57,KAdj,Prod.ext_iff,abs_le] at * <;>
    omega

/-- On the recovered line, *every* strictly South King move
has a horizontal reply. During this phase only the time to
the real South edge runs down, and no future white move is
assumed when selecting the reply. -/
theorem southRun57 {n j : ℕ} {q w u : P45} {s : ℤ}
    (ds : s= -1 ∨ s=1)
    (on2 : OnBoard n (cell57 q s 2 (-1))) (on3 : OnBoard n (cell57 q s 3 (-1)))
    (h : tempoGuard57 q s j w)
    (m : WMove n w q (payLane57 q s j) u q) (dy : u.2+1=w.2) :
    let f := payLane57 q s (j+1)
    BMove n u q (payLane57 q s j) f ∧ f≠q ∧ tempoGuard57 q s (j+1) u ∧
    f.2=(payLane57 q s j).2 := by
  obtain ⟨g0,ne,sep⟩ := laneSide57 ds h m dy
  have two : j%2=0 ∨ j%2=1 := by omega
  have moveOn : OnBoard n (payLane57 q s (j+1)) := by
    rcases two with h|h
    · have e : (j+1)%2=1 := by omega
      simpa [payLane57,e] using on3
    · have e : (j+1)%2=0 := by omega
      simpa [payLane57,e] using on2
  have hop : KAdj (payLane57 q s j) (payLane57 q s (j+1)) := by
    rcases two with h|h
    · have e : (j+1)%2=1 := by omega
      rcases ds with rfl|rfl <;> simp [payLane57,h,e] <;> geo57
    · have e : (j+1)%2=0 := by omega
      rcases ds with rfl|rfl <;> simp [payLane57,h,e] <;> geo57
  have off : ¬DefenseLine q (payLane57 q s (j+1)) := by
    have D : (j+1)%2=0 ∨ (j+1)%2=1 := by omega
    rcases D with e|e <;> rcases ds with rfl|rfl <;> simp [payLane57,e] <;> geo57
  exact ⟨⟨moveOn,hop,Ne.symm ne,sep,Or.inr (centre_not_attacked off)⟩,
    by simp [payLane57,cell57,Prod.ext_iff],g0,rfl⟩

/-- The full remaining clock at the named four-move switch.
After enough South King turns, Black is late to every
true edge irrespective of the final mating plan. -/
theorem laneClockEnd57 {n g j k : ℕ} {L s : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (gp : 1≤g) (wi : (g:ℤ)+13≤L)
    (ds : s= -1 ∨ s=1) (late : (k:ℤ)≤L-(g:ℤ)-7) :
    let q := sb52 L g (-2+2*s,-1)
    let b := payLane57 q (-s) j
    Start n w q b → ¬Win n k w q b := by
  dsimp only
  intro st win
  obtain ⟨a,face⟩ := hasFace52 (by omega : 2≤n) st win
  have d := face.1.1
  have e : j%2=0 ∨ j%2=1 := by omega
  rcases e with e|e <;> rcases ds with rfl|rfl <;> cases a <;>
    simp [payLane57,e] at * <;> geo57

#print axioms avoidRatchet57
#print axioms southRun57
#print axioms laneClockEnd57
end OMA.S_oeis_a225551.SolLower57

