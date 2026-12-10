import L57Clash

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000

def swing57 (t : ℕ) : ℤ := if t%2=0 then -2 else -4
def drip57 (t : ℕ) : ℤ := -2*(t:ℤ)
def old57 (t : ℕ) : P45 :=
  if t=0 then (-1,2) else (swing57 (t+1),drip57 t+3)

local macro "geo57" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

private theorem swingNext57 (t : ℕ) :
    (swing57 t= -2 ∧ swing57 (t+1)= -4) ∨
    (swing57 t= -4 ∧ swing57 (t+1)= -2) := by
  by_cases h : t%2=0
  · left
    have e : (t+1)%2≠0 := by omega
    simp [swing57,h,e]
  · right
    have e : (t+1)%2=0 := by omega
    simp [swing57,h,e]

private theorem shortAt57 {n g t : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (deep : 5-(L-(g:ℤ))≤drip57 t) :
    let c := swing57 t
    let y := drip57 t
    WMove n (sb52 L g (c,y+2)) (sb52 L g (old57 t)) (sb52 L g (c,y))
      (sb52 L g (c,y+2)) (sb52 L g (c,y+1)) ∧
      sb52 L g (c,y+1)≠sb52 L g (old57 t) := by
  dsimp only
  have nonpos : drip57 t≤0 := by simp [drip57]
  by_cases t0 : t=0
  · subst t
    simp only [swing57,drip57,old57,if_pos rfl,Int.reduceNeg, Int.reduceMul,Int.reduceAdd]
    refine ⟨Or.inr ⟨rfl,by geo57,by geo57,by geo57,(-1,-1),by decide,1,by decide,by geo57,?_⟩,by geo57⟩
    intro i lo hi bad
    omega
  · rw [old57,if_neg t0]
    rcases swingNext57 t with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      refine ⟨Or.inr ⟨rfl,by geo57,by geo57,by geo57,(1,-1),by decide,2,by decide,by geo57,?_⟩,by geo57⟩
      intro i lo hi bad
      rcases bad with e|e <;> geo57
    · rw [a,b]
      refine ⟨Or.inr ⟨rfl,by geo57,by geo57,by geo57,(-1,-1),by decide,2,by decide,by geo57,?_⟩,by geo57⟩
      intro i lo hi bad
      rcases bad with e|e <;> geo57

/-- A bad but fully legal response macro. Its one Queen move
is followed by two South King moves. Black goes down twice,
so repeating the macro repeatedly outspends a debit per Queen. -/
private theorem macro57 {n g j z : ℕ} {L c s y : ℤ} {A P C Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xy : (c= -2 ∧ s= -1) ∨ (c= -4 ∧ s=1))
    (top : y≤0) (depth : 5-(L-(g:ℤ))+2≤y)
    (path : RootLine38 n A P C j z (sb52 L g (c,y+2)) Q (sb52 L g (c,y)))
    (move : WMove n (sb52 L g (c,y+2)) Q (sb52 L g (c,y))
      (sb52 L g (c,y+2)) (sb52 L g (c,y+1)))
    (diff : sb52 L g (c,y+1)≠Q) :
    RootLine38 n A P C (j+2) (z+1)
      (sb52 L g (c+2*s,y)) (sb52 L g (c,y+1)) (sb52 L g (c+2*s,y-2)) := by
  have r1 : BMove n (sb52 L g (c,y+2)) (sb52 L g (c,y+1)) (sb52 L g (c,y))
      (sb52 L g (c+s,y-1)) := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have m2 : WMove n (sb52 L g (c,y+2)) (sb52 L g (c,y+1)) (sb52 L g (c+s,y-1))
      (sb52 L g (c+s,y+1)) (sb52 L g (c,y+1)) := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact Or.inl ⟨rfl,by geo57,by geo57,by geo57,by geo57,by geo57⟩
  have r2 : BMove n (sb52 L g (c+s,y+1)) (sb52 L g (c,y+1)) (sb52 L g (c+s,y-1))
      (sb52 L g (c+s,y-2)) := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have m3 : WMove n (sb52 L g (c+s,y+1)) (sb52 L g (c,y+1)) (sb52 L g (c+s,y-2))
       (sb52 L g (c+2*s,y)) (sb52 L g (c,y+1)) := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact Or.inl ⟨rfl,by geo57,by geo57,by geo57,by geo57,by geo57⟩
  have r3 : BMove n (sb52 L g (c+2*s,y)) (sb52 L g (c,y+1)) (sb52 L g (c+s,y-2))
       (sb52 L g (c+2*s,y-2)) := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have first := path.queen move diff r1 (by geo57)
  have second := first.king m2 r2 (by geo57)
  exact second.king m3 r3 (by geo57)

/-- A root-attached family, not just an interior translated
picture. For each macro one paid white move allows two real
Black ranks to be lost, along one *chosen* black line. -/
theorem ratchetRoot57 (l g t : ℕ) (even : l%2=0) (one : 1≤g) (wide : g+10≤l)
    (enough : 2*t+5≤l-g) :
    let L : ℤ := l
    let c := swing57 t
    let y := drip57 t
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 L) (l+g+5+2*t) (9+t)
      (sb52 L g (c,y+2)) (sb52 L g (old57 t)) (sb52 L g (c,y)) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have room : (g:ℤ)+10≤(l:ℤ) := by omega
  induction t with
  | zero =>
    simpa [swing57,drip57,old57] using (contactRoot57 l g even one wide).1
  | succ t ih =>
    let s : ℤ := if t%2=0 then -1 else 1
    have sx : (swing57 t= -2 ∧ s= -1) ∨ (swing57 t= -4 ∧ s=1) := by
      by_cases h : t%2=0 <;> simp [swing57,s,h]
    have nx : swing57 (t+1)=swing57 t+2*s := by
      rcases swingNext57 t with ⟨e,f⟩|⟨e,f⟩ <;>
        rcases sx with ⟨ex,sx⟩|⟨ex,sx⟩ <;> omega
    have newOld : old57 (t+1)=(swing57 t,drip57 t+1) := by
      have f : swing57 ((t+1)+1)=swing57 t := by
        have mod : ((t+1)+1)%2=t%2 := by omega
        simp [swing57,mod]
      simp [old57,drip57,f]
      omega
    have gy : drip57 t≤0 := by simp [drip57]
    have dy : 5-((l:ℤ)-(g:ℤ))+2≤drip57 t := by simp [drip57];omega
    have ny : drip57 (t+1)=drip57 t-2 := by simp [drip57];omega
    obtain ⟨m,diff⟩ := shortAt57 (t:=t) bd room (by omega)
    have next := macro57 bd room sx gy dy (ih (by omega)) m diff
    have count : l+g+5+2*(t+1)=(l+g+5+2*t)+2 := by omega
    rw [nx,ny,newOld,count]
    have yh : drip57 t-2+2=drip57 t := by omega
    rw [yh]
    exact next

/-- At the real South edge the final short protected landing
mates now, with all replies ruled out, rather than merely
triggering an eligibility cutoff. -/
theorem ratchetMate57 (l g t : ℕ) (even : l%2=0) (one : 1≤g)
    (r : l=g+2*t+5) (size : 6≤t) :
    let L : ℤ := l
    let n := 2*l+1
    let c := swing57 t
    let y := drip57 t
    let w := sb52 L g (c,y+2)
    let q := sb52 L g (old57 t)
    let b := sb52 L g (c,y)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+5+2*t) (9+t) w q b ∧
    ((l+g+14+3*t:ℕ):ℤ)+((t-5:ℕ):ℤ)=3*L-(g:ℤ)-1 ∧
    1≤t-5 ∧ Win n 1 w q b := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have rr : (g:ℤ)+10≤(l:ℤ) := by omega
  have dd : drip57 t=5-((l:ℤ)-(g:ℤ)) := by simp [drip57];omega
  have ⟨m,_⟩ := shortAt57 (t:=t) bd rr (by omega)
  refine ⟨ratchetRoot57 l g t even one (by omega) (by omega),by omega,by omega,?_⟩
  let W := sb52 (l:ℤ) g (swing57 t,drip57 t+2)
  let Q := sb52 (l:ℤ) g (swing57 t,drip57 t+1)
  let B := sb52 (l:ℤ) g (swing57 t,drip57 t)
  have hit : Attacked W Q B := nearQueen46 (by dsimp [W,Q,B];geo57)
  refine ⟨W,Q,m,Or.inl hit,?_⟩
  intro f ans
  have on := ans.1
  have hop := ans.2.1
  have sep := ans.2.2.2.1
  have row : f.2=B.2 := by
    have h : f.2≤B.2 ∨ f.2=B.2+1 := by dsimp [B] at *;geo57
    rcases h with h|h
    · dsimp [B] at *;geo57
    · exact (sep (by dsimp [W,B] at *;geo57)).elim
  have off : f≠Q := by dsimp [B,Q] at *;geo57
  exact (ans.2.2.2.2.resolve_left off (nearQueen46 (by dsimp [B,Q] at *;geo57))).elim

#print axioms ratchetRoot57
#print axioms ratchetMate57
end OMA.S_oeis_a225551.SolLower57

