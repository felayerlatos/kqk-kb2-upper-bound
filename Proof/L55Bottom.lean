import L55West

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
open private sameFile52 from L52Face
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1050000

def south55 (L : ℤ) (g : ℕ) (p : P45) : P45 :=
  sb52 L g (p.1,5-(L-(g:ℤ))+p.2)

local macro "geo55" : tactic =>
  `(tactic| (simp [south55,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- If the King follows on the same file from distance three,
the black King has only the downward step on that file. -/
theorem onlyDown55 {n g : ℕ} {L y : ℤ} {f : P45}
    (_bd : (n:ℤ)=2*L+1)
    (m : BMove n (sb52 L g (0,y+2)) (sb52 L g (-1,4)) (sb52 L g (0,y)) f)
    (file : f.1=(sb52 L g (0,y)).1) :
    f=sb52 L g (0,y-1) ∧ 5-(L-(g:ℤ))<y := by
  have hop := m.2.1
  have on := m.1
  have sep := m.2.2.2.1
  have dy : f.2=(sb52 L g (0,y-1)).2 := by
    by_contra! no
    exact sep (by geo55)
  exact ⟨by geo55,by geo55⟩

theorem followKing55 {n g : ℕ} {L y : ℤ}
    (bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+10≤L)
    (low : 5-(L-(g:ℤ))≤y) (high : y≤-1) :
    WMove n (sb52 L g (0,y+3)) (sb52 L g (-1,4)) (sb52 L g (0,y))
      (sb52 L g (0,y+2)) (sb52 L g (-1,4)) := by
  exact Or.inl ⟨rfl,by geo55,by geo55,by geo55,by geo55,by geo55⟩

theorem keepDown55 {n g : ℕ} {L y : ℤ}
    (bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+10≤L)
    (low : 5-(L-(g:ℤ))<y) (high : y≤-1) :
    BMove n (sb52 L g (0,y+2)) (sb52 L g (-1,4)) (sb52 L g (0,y)) (sb52 L g (0,y-1)) := by
  exact ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩

private theorem bottomOneReply55 {n g : ℕ} {L : ℤ} {f : P45}
    (_bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+10≤L)
    (m : BMove n (south55 L g (0,2)) (sb52 L g (-1,4)) (south55 L g (0,0)) f) :
    f=south55 L g (1,0) := by
  have bf := m.1
  have hop := m.2.1
  have sep := m.2.2.2.1
  have y : f.2=(south55 L g (0,0)).2 := by
    by_contra! ny
    exact sep (by geo55)
  have x : f.1=(south55 L g (1,0)).1 := by
    by_contra! notR
    have left : f=south55 L g (-1,0) := by geo55
    have ne : f≠sb52 L g (-1,4) := by geo55
    exact m.2.2.2.2.resolve_left ne (sameFile52 ne.symm (by geo55) (by geo55))
  geo55

private theorem bottomTwoReply55 {n g : ℕ} {L : ℤ} {f : P45}
    (_bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+10≤L)
    (m : BMove n (south55 L g (0,2)) (sb52 L g (2,1)) (south55 L g (1,0)) f) :
    f=south55 L g (0,0) := by
  have bf := m.1
  have hop := m.2.1
  have sep := m.2.2.2.1
  have ne : f≠sb52 L g (2,1) := by geo55
  have non : ¬Attacked (south55 L g (0,2)) (sb52 L g (2,1)) f := m.2.2.2.2.resolve_left ne
  have notRight : f.1≠(sb52 L g (2,1)).1 := by
    intro same
    exact non (sameFile52 ne.symm same.symm (by geo55))
  have y : f.2=(south55 L g (0,0)).2 := by
    by_contra! notS
    exact sep (by geo55)
  geo55

/-- The straight escape to the real South rim has a real
three-move forced mate, not just a failed eligibility test. -/
theorem nadirWin55 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (r : (g:ℤ)+10≤L) :
    Win n 3 (south55 L g (0,3)) (sb52 L g (-1,4)) (south55 L g (0,0)) := by
  let w := south55 L g (0,2)
  let b := south55 L g (0,0)
  let t := south55 L g (1,0)
  let q := sb52 L g (-1,4)
  let q2 := sb52 L g (2,1)
  let q3 := south55 L g (6-(L-(g:ℤ)),0)
  have r1 : BMove n w q b t :=
    ⟨by dsimp [t];geo55,by dsimp [b,t];geo55,by dsimp [t,w];geo55,by dsimp [t,w];geo55,
      Or.inr (centre_not_attacked (by dsimp [q,t];geo55))⟩
  have r2 : BMove n w q2 t b :=
    ⟨by dsimp [b];geo55,by dsimp [b,t];geo55,by dsimp [b,w];geo55,by dsimp [b,w];geo55,
      Or.inr (centre_not_attacked (by dsimp [q2,b];geo55))⟩
  refine ⟨w,q,?_,Or.inr ⟨t,r1⟩,?_⟩
  · exact Or.inl ⟨rfl,by dsimp [w];geo55,by dsimp [w];geo55,by dsimp [w,q];geo55,by dsimp [w];geo55,by dsimp [w];geo55⟩
  intro f mr
  have ef : f=t := bottomOneReply55 bd r mr
  rw [ef]
  refine ⟨by dsimp [q,t];geo55,?_⟩
  refine ⟨w,q2,?_,Or.inr ⟨b,r2⟩,?_⟩
  · right
    refine ⟨rfl,by dsimp [q2];geo55,by dsimp [q2,w];geo55,by dsimp [q2,t];geo55,
        (1,-1),by decide,3,by decide,by dsimp [q,q2];geo55,?_⟩
    intro i lo hi no
    rcases no with a|a <;> dsimp [w,q,t] at a <;> geo55
  intro f mr
  have ef : f=b := bottomTwoReply55 bd r mr
  rw [ef]
  refine ⟨by dsimp [q2,b];geo55,?_⟩
  have ck : Attacked w q3 b :=
    sameRow49 (by dsimp [q3,b];geo55) (by dsimp [q3,b];geo55) (by dsimp [q3,w];geo55)
  refine ⟨w,q3,?_,Or.inl ck,?_⟩
  · right
    let j := (L-(g:ℤ)-4).toNat
    have len : (j:ℤ)=L-(g:ℤ)-4 := by dsimp [j];omega
    refine ⟨rfl,by dsimp [q3];geo55,by dsimp [q3,w];geo55,by dsimp [q3,b];geo55,
         (-1,-1),by decide,j,by omega,by dsimp [q2,q3];geo55,?_⟩
    intro i lo hi no
    rcases no with a|a <;> dsimp [w,q2,b] at a <;> geo55
  intro f mr
  have hop := mr.2.1
  have bo := mr.1
  have sep := mr.2.2.2.1
  have y : f.2=b.2 := by
    by_contra! no
    exact sep (by dsimp [b,w] at *;geo55)
  have ne : f≠q3 := by dsimp [q3,b] at *;geo55
  have row : q3.2=f.2 := by dsimp [q3,b] at *;geo55
  exact (mr.2.2.2.2.resolve_left ne (sameRow49 ne.symm row (by dsimp [q3,w];geo55))).elim

theorem downRoot55 (l g j : ℕ) (even : l%2=0) (pos : 1≤g)
    (wide : g+10≤l) (room : j≤l-g-6) :
    let L : ℤ := l
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 L) (l+g+5+j) 7
      (sb52 L g (0,2-(j:ℤ))) (sb52 L g (-1,4)) (sb52 L g (0,-1-(j:ℤ))) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have wr : (g:ℤ)+10≤(l:ℤ) := by omega
  induction j with
  | zero =>
    have card : RailCard54 ((l:ℤ)-(g:ℤ)) (-1,4) := Or.inr (Or.inl rfl)
    obtain ⟨base,_,_,_⟩ := rootEarlyClock54 l g even pos (by omega) card
    obtain ⟨m,_,b⟩ := earlyKingBreak54 bd (by omega) card
    simpa using base.king m b (by geo55)
  | succ j ih =>
    have old := ih (by omega)
    let y : ℤ := -1-(j:ℤ)
    have a : 2-(j:ℤ)=y+3 := by dsimp [y];omega
    have b : 2-((j+1:ℕ):ℤ)=y+2 := by dsimp [y];omega
    have low : 5-((l:ℤ)-(g:ℤ))<y := by dsimp [y];omega
    have high : y≤-1 := by dsimp [y];omega
    have c : -1-((j+1:ℕ):ℤ)=y-1 := by dsimp [y];omega
    rw [a] at old
    rw [b,c]
    exact old.king (followKing55 bd wr (le_of_lt low) high)
      (keepDown55 bd wr low high) (by geo55)

/-- If Black commits to the persistent original-file run,
the fixed root can reach a three-move win inside the original
clock. This is not a quantification over the other black policies. -/
theorem rootBottom55 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+10≤l) :
    let n := 2*l+1
    let L : ℤ := l
    let j := l-g-6
    let k := l-g-7
    let w := south55 L g (0,3)
    let b := south55 L g (0,0)
    let q := sb52 L g (-1,4)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+5+j) 7 w q b ∧
    ((l+g+5+j:ℕ):ℤ)+7+(k:ℤ)=3*L-(g:ℤ)-1 ∧
    3≤k ∧ Win n 3 w q b := by
  dsimp only
  have h := downRoot55 l g (l-g-6) even pos wide le_rfl
  have a : (2:ℤ)-((l-g-6:ℕ):ℤ)=5-((l:ℤ)-(g:ℤ))+3 := by omega
  have b : (-1:ℤ)-((l-g-6:ℕ):ℤ)=5-((l:ℤ)-(g:ℤ))+0 := by omega
  rw [a,b] at h
  exact ⟨h,by omega,by omega,nadirWin55 (by omega) (by omega)⟩

#print axioms onlyDown55
#print axioms nadirWin55
#print axioms rootBottom55
end OMA.S_oeis_a225551.SolLower55
