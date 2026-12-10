import L55Quota

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
open private sbLine52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

def OneColumn55 (q : P45) (z : ℤ) : Prop := z=q.2-1 ∨ z=q.2 ∨ z=q.2+1

local macro "geo55" : tactic =>
  `(tactic| (simp [chaseW55,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem zMove55 {n g : ℕ} {L h z : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (h0 : 0≤h) (h1 : h≤1) (card : RailCard54 (L-(g:ℤ)) q) (dest : OneColumn55 q z) :
    Tall55 z ∧ WMove n (chaseW55 L g) (sb52 L g q) (sb52 L g (0,h))
      (chaseW55 L g) (sb52 L g (0,z)) := by
  have shape : Tall55 z ∧ OnBoard n (sb52 L g (0,z)) := by
    unfold Tall55
    unfold OneColumn55 at dest
    rcases card with a|a|a <;> rw [a] at dest <;> geo55
  have qx : q.1= -1 := by rcases card with a|a|a <;> rw [a]
  refine ⟨shape.1,Or.inr ⟨rfl,shape.2,by geo55,?_,?_⟩⟩
  · have tall := shape.1
    unfold Tall55 at tall
    geo55
  · rcases dest with below|level|above
    · refine ⟨(1,-1),by decide,1,by decide,by geo55,?_⟩
      intro i lo hi hit
      omega
    · refine ⟨(1,0),by decide,1,by decide,by geo55,?_⟩
      intro i lo hi hit
      omega
    · refine ⟨(1,1),by decide,1,by decide,by geo55,?_⟩
      intro i lo hi hit
      omega

/-- All legal White queen moves onto the original central file
are exactly the one-column-height family, not one preferred
queen check. The common Black reply is the west transfer. -/
theorem landCentral55 {n g k : ℕ} {L h : ℤ} {q : P45} {z : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) (h0 : 0≤h) (h1 : h≤1)
    (card : RailCard54 (L-(g:ℤ)) q) (clk : (k:ℤ)≤L-(g:ℤ)-3)
    (st : Start n (chaseW55 L g) (sb52 L g q) (sb52 L g (0,h)))
    (m : WMove n (chaseW55 L g) (sb52 L g q) (sb52 L g (0,h))
          (chaseW55 L g) (sb52 L g (0,z))) :
    OneColumn55 q z ∧ BMove n (chaseW55 L g) (sb52 L g (0,z)) (sb52 L g (0,h)) (sb52 L g (-1,0)) ∧
    ¬Win n k (chaseW55 L g) (sb52 L g (0,z)) (sb52 L g (-1,0)) := by
  have queen : Reach (fun t=>t=chaseW55 L g ∨ t=sb52 L g (0,h)) (sb52 L g q) (sb52 L g (0,z)) := by
    rcases m with king|qm
    · exact (king.2.2.1.1 rfl).elim
    · exact qm.2.2.2.2
  have ray := (sbLine52 L g q (0,z)).1 (reachLine51 queen)
  have qx : q.1= -1 := by rcases card with a|a|a <;> rw [a]
  have d : OneColumn55 q z := by unfold OneColumn55;geo55
  have big := (zMove55 bd wide h0 h1 card d).1
  have band : AboveOrBelow55 z := by unfold Tall55 at big;unfold AboveOrBelow55;omega
  obtain ⟨rep,nc,_,_,_⟩ := westSeats55 (g:=g) (L:=L) bd (by omega) (c:=0) (by omega) (by decide) h0 h1 band
  refine ⟨d,rep,?_⟩
  have e : (-1:ℤ)+1=0 := by decide
  have e0 : (0:ℤ)-1= -1 := by decide
  have fin := stepStart st m rep nc
  have next : Start n (chaseW55 L g) (sb52 L g ((-1:ℤ)+1,z)) (sb52 L g (-1,0)) := by
    simpa only [e,e0] using fin
  have ans := westQuota55 (g:=g) (L:=L) (c:=-1) bd wide (by omega) (by decide) big clk next
  simpa only [e] using ans

/-- The complete first file-seal class is defensible at the
root clock after r-10 neutral rounds, including the immediate
r=10 branch. No extra renewal of the clock is used. -/
theorem rootFirstColumn55 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+10≤l)
    {q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q) {z : ℤ} (dest : OneColumn55 q z) :
    let L : ℤ := l
    let n := 2*l+1
    let t := l-g-10
    let k := l-g-3
    let Q := sb52 L g (0,z)
    let W := chaseW55 L g
    let F := sb52 L g (-1,0)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+4+t) 8 W Q F ∧
    ((((l+g+4+t):ℕ):ℤ)+8+(k:ℤ)=3*L-(g:ℤ)-1) ∧ ¬Win n k W Q F := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have w : (g:ℤ)+10≤(l:ℤ) := by omega
  let t := l-g-10
  let h := 1-phase54 t
  have lim := phaseRange54 t
  have lo : 0≤h := by dsimp [h];omega
  have hi : h≤1 := by dsimp [h];omega
  obtain ⟨root,st,_⟩ := rootHighRail54 l g even pos (by omega) card t
  obtain ⟨_,m⟩ := zMove55 (h:=h) bd w lo hi card dest
  obtain ⟨_,rep,tail⟩ := landCentral55 (k:=l-g-3) bd w lo hi card (by omega) st m
  have qx : q.1= -1 := by rcases card with a|a|a <;> rw [a]
  have diff : sb52 (l:ℤ) g (0,z)≠sb52 (l:ℤ) g q := by geo55
  have nc : sb52 (l:ℤ) g (-1,0)≠sb52 (l:ℤ) g (0,z) := by geo55
  exact ⟨root.queen m diff rep nc,by dsimp [t];omega,tail⟩

#print axioms landCentral55
#print axioms rootFirstColumn55
end OMA.S_oeis_a225551.SolLower55
