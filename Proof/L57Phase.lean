import L57Reroute
import L57Ratchet

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000

local macro "geo57" : tactic =>
  `(tactic| (simp [cell57,Vane57,sb52,loc45,payLane57,tempoGuard57,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

/-- No legal White move at the aligned contact can go South:
the downward King landing is adjacent to Black, and Queen
moves do not move the King. The unpaid second turn really
is the earliest it can occur from that entrance. -/
theorem contactNotSouth57 {n g : ℕ} {L : ℤ} {U Q : P45}
    (m : WMove n (sb52 L g (-2,2)) (sb52 L g (-1,2)) (sb52 L g (-2,0)) U Q) :
    (sb52 L g (-2,2)).2≤U.2 := by
  by_contra! d
  have change : U≠sb52 L g (-2,2) := by intro e;rw [e] at d;omega
  obtain ⟨_,hop,_,notAdj⟩ := kingAhead53 m change
  exact notAdj (by geo57)

theorem rootRecover57 (l g : ℕ) (even : l%2=0) (gp : 1≤g) (wi : g+13≤l)
    {s : ℤ} (side : s= -1 ∨ s=1) :
    let L : ℤ := l
    let n := 2*l+1
    let w := sb52 L g (-2+2*s,0)
    let q := sb52 L g (-2+2*s,-1)
    let b := payLane57 q (-s) 0
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+7) 11 w q b ∧
    Start n w q b ∧ tempoGuard57 q (-s) 0 w ∧
    (((l+g+18:ℕ):ℤ)+(2*((l:ℤ)-(g:ℤ))-19)=3*L-(g:ℤ)-1) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have wide : (g:ℤ)+10≤(l:ℤ) := by omega
  obtain ⟨base,st0,_⟩ := contactRoot57 l g even gp (by omega)
  obtain ⟨m1,p1⟩ := shortFirst57 bd wide
  have r1 := (p1 (sb52 (l:ℤ) g (-2+s,-1))).2 ⟨s,side,rfl⟩
  obtain ⟨m2,_⟩ := shortKing57 bd wide side
  obtain ⟨r2,m3,r3,m4,r4,cell,_⟩ :=
    avoidRatchet57 (n:=2*l+1) (g:=g) (L:=(l:ℤ)) (c:=-2) (y:=0)
      bd wide (by decide) side (by decide) (by omega)
  have nq : sb52 (l:ℤ) g (-2,1)≠sb52 (l:ℤ) g (-1,2) := by geo57
  have h1 : sb52 (l:ℤ) g (-2+s,-1)≠sb52 (l:ℤ) g (-2,1) := by geo57
  have h2 : sb52 (l:ℤ) g (-2+2*s,-2)≠sb52 (l:ℤ) g (-2,1) := by geo57
  have h3 : sb52 (l:ℤ) g (-2+s,-2)≠sb52 (l:ℤ) g (-2,1) := by geo57
  have h4 : sb52 (l:ℤ) g (-2,-2)≠sb52 (l:ℤ) g (-2+2*s,-1) := by geo57
  have n4 : sb52 (l:ℤ) g (-2+2*s,-1)≠sb52 (l:ℤ) g (-2,1) := by geo57
  have r2' : BMove (2*l+1) (sb52 (l:ℤ) g (-2+s,1)) (sb52 (l:ℤ) g (-2,1)) (sb52 (l:ℤ) g (-2+s,-1))
      (sb52 (l:ℤ) g (-2+2*s,-2)) := by simpa using r2
  have h1p := base.queen m1 nq r1 h1
  have h2p := h1p.king m2 r2' h2
  have h3p := h2p.king m3 r3 h3
  have h4p := h3p.queen m4 n4 r4 h4
  have st := stepStart (stepStart (stepStart (stepStart st0 m1 r1 h1) m2 r2' h2) m3 r3 h3) m4 r4 h4
  have cb : sb52 (l:ℤ) g (-2,-2)=payLane57 (sb52 (l:ℤ) g (-2+2*s,-1)) (-s) 0 := by
    simpa [payLane57] using cell
  rw [←cb]
  have clock : (l+g+5+1+1:ℕ)=l+g+7 := by omega
  rw [clock] at h4p
  exact ⟨h4p,st,by geo57,by omega⟩

/-- Semantics of the restricted phase. At a positive depth
it quantifies over *all* legal South-going white King moves,
then uses one Black answer. All other white choices are
explicitly outside this predicate. -/
def SouthPhase57 (n k : ℕ) : ℕ → P45 → P45 → P45 → Prop
  | 0, w, q, b => ¬Win n k w q b
  | d+1, w, q, b => ∀ U, WMove n w q b U q → U.2+1=w.2 →
    ∃ f, BMove n U q b f ∧ f≠q ∧ SouthPhase57 n k d U q f

private theorem lanePhase57 {n g : ℕ} {L s : ℤ}
    (bd : (n:ℤ)=2*L+1) (gp : 1≤g) (wi : (g:ℤ)+13≤L)
    (side : s= -1 ∨ s=1) {k : ℕ} (time : (k:ℤ)≤L-(g:ℤ)-7) (d : ℕ) :
    let q := sb52 L g (-2+2*s,-1)
    ∀ (j : ℕ) (w : P45), tempoGuard57 q (-s) j w → Start n w q (payLane57 q (-s) j) →
      SouthPhase57 n k d w q (payLane57 q (-s) j) := by
  dsimp only
  induction d with
  | zero =>
    intro j w _ st
    exact laneClockEnd57 bd gp wi side time st
  | succ d ih =>
    intro j w h st U m dy
    have dir : -s= -1 ∨ -s=1 := by omega
    have o2 : OnBoard n (cell57 (sb52 L g (-2+2*s,-1)) (-s) 2 (-1)) := by
      rcases side with rfl|rfl <;> geo57
    have o3 : OnBoard n (cell57 (sb52 L g (-2+2*s,-1)) (-s) 3 (-1)) := by
      rcases side with rfl|rfl <;> geo57
    obtain ⟨r,ne,h2,_⟩ := southRun57 dir o2 o3 h m dy
    exact ⟨_,r,ne,ih (j+1) U h2 (stepStart st m r ne)⟩

/-- On the nominated root branch after the two flat answers,
the length of the verified phase grows with the real width.
This is not a claim about interruptions with a Queen move
or a King turn not going South. -/
theorem rootSouthPhase57 (l g : ℕ) (even : l%2=0) (gp : 1≤g) (wi : g+13≤l)
    {s : ℤ} (side : s= -1 ∨ s=1) :
    let L : ℤ := l
    let n := 2*l+1
    let w := sb52 L g (-2+2*s,0)
    let q := sb52 L g (-2+2*s,-1)
    let b := payLane57 q (-s) 0
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+7) 11 w q b ∧
    (((l+g+18:ℕ):ℤ)+((l-g-12:ℕ):ℤ)+((l-g-7:ℕ):ℤ)=3*L-(g:ℤ)-1) ∧
    SouthPhase57 n (l-g-7) (l-g-12) w q b := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  obtain ⟨route,st,guard,_⟩ := rootRecover57 l g even gp wi side
  exact ⟨route,by omega,lanePhase57 bd gp (by omega) side (by omega) (l-g-12) 0 _ guard st⟩

#print axioms contactNotSouth57
#print axioms rootRecover57
#print axioms rootSouthPhase57
end OMA.S_oeis_a225551.SolLower57
