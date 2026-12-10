import L54Relay
import L51Delay

namespace OMA.S_oeis_a225551.SolLower54
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

local macro "geo54" : tactic =>
  `(tactic| (simp [dp51,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

/-- Relative to the eastern queen site, the joint west ray
intersection still has exactly three shapes at every width. -/
theorem bothWest54 {r : ℤ} {q : P45} (wide : 9≤r)
    (ray : DefenseLine (r-3,4) q)
    (first : DefenseLine q (-1,-1)) (second : DefenseLine q (-1,0)) :
    RailCard54 r q := by
  unfold RailCard54
  geo54

theorem wideEdge54 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) :
    let W := sb52 L g (-2,2)
    let Q := sb52 L g (L-(g:ℤ)-3,4)
    WMove n W (sb52 L g (1,4)) (sb52 L g (0,1)) W Q ∧
    BMove n W Q (sb52 L g (0,1)) (sb52 L g (0,0)) := by
  dsimp only
  let m := (L-(g:ℤ)-4).toNat
  have len : (m:ℤ)=L-(g:ℤ)-4 := by dsimp [m];omega
  constructor
  · right
    refine ⟨rfl,by geo54,by geo54,by geo54,(1,0),by decide,m,by omega,by geo54,?_⟩
    intro i lo hi e
    rcases e with e|e <;> geo54
  · exact ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked (by geo54))⟩

theorem wideCardMove54 {n g : ℕ} {L : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (card : RailCard54 (L-(g:ℤ)) q) :
    let W := sb52 L g (-2,2)
    let V := sb52 L g q
    WMove n W (sb52 L g (L-(g:ℤ)-3,4)) (sb52 L g (0,0)) W V ∧
    BMove n W V (sb52 L g (0,0)) (sb52 L g (0,1)) ∧
    sb52 L g (0,1)≠V := by
  dsimp only
  refine ⟨?_,?_⟩
  · let m := (L-(g:ℤ)-2).toNat
    have len : (m:ℤ)=L-(g:ℤ)-2 := by dsimp [m];omega
    rcases card with e|e|e <;> subst q
    · right
      refine ⟨rfl,by geo54,by geo54,by geo54,(-1,-1),by decide,m,by omega,by geo54,?_⟩
      intro i lo hi e
      rcases e with e|e <;> geo54
    · right
      refine ⟨rfl,by geo54,by geo54,by geo54,(-1,0),by decide,m,by omega,by geo54,?_⟩
      intro i lo hi e
      rcases e with e|e <;> geo54
    · right
      refine ⟨rfl,by geo54,by geo54,by geo54,(-1,1),by decide,m,by omega,by geo54,?_⟩
      intro i lo hi e
      rcases e with e|e <;> geo54
  · have openQ := (cardClear54 wide card).1
    exact neutralRail54 (h:=0) bd wide (by decide) (by decide) openQ
      (Or.inl (by geo54))

/-- The generalized broken entry itself is on the fixed
root history. Only the last horizontal queen ray length
varies with the true board edge. -/
theorem rootWideEdge54 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+9≤l) :
    let L : ℤ := l
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 L) (l+g+3) 6
      (sb52 L g (-2,2)) (sb52 L g (L-(g:ℤ)-3,4)) (sb52 L g (0,0)) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have line := rootDelay51 l g even pos (by omega)
  have q1 : WMove (2*l+1) (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (3,1)) (dp51 (l:ℤ) g (0,0))
      (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (2,1)) := by
    right
    refine ⟨rfl,by geo54,by geo54,by geo54,(-1,0),by decide,1,by decide,by geo54,?_⟩
    intro i lo hi _
    omega
  have r1 := (delayFirstReply51 bd pos (by omega) (dp51 (l:ℤ) g (1,-1))).2 rfl
  have step := line.queen q1 (by geo54) r1 (by geo54)
  have k1 : WMove (2*l+1) (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (2,1)) (dp51 (l:ℤ) g (1,-1))
      (dp51 (l:ℤ) g (-1,-1)) (dp51 (l:ℤ) g (2,1)) :=
    Or.inl ⟨rfl,by geo54,by geo54,by geo54,by geo54,by geo54⟩
  have r2 := (delayLastReply51 bd pos (by omega) (dp51 (l:ℤ) g (1,-2))).2 rfl
  have step2 := step.king k1 r2 (by geo54)
  have eW : dp51 (l:ℤ) g (-1,-1)=sb52 (l:ℤ) g (-2,2) := by geo54
  have eQ : dp51 (l:ℤ) g (2,1)=sb52 (l:ℤ) g (1,4) := by geo54
  have eB : dp51 (l:ℤ) g (1,-2)=sb52 (l:ℤ) g (0,1) := by geo54
  rw [eW,eQ,eB] at step2
  obtain ⟨q2,r3⟩ := wideEdge54 (g:=g) bd (by omega)
  have final := step2.queen q2 (by geo54) r3 (by geo54)
  have kings : l+1+(g+1)+1=l+g+3 := by omega
  simpa only [kings] using final

theorem rootRailCard54 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+9≤l)
    {q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+g+3) 7
      (sb52 (l:ℤ) g (-2,2)) (sb52 (l:ℤ) g q) (sb52 (l:ℤ) g (0,1)) := by
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have start := rootWideEdge54 l g even pos wide
  obtain ⟨m,r,ne⟩ := wideCardMove54 bd (by omega) card
  have diff : sb52 (l:ℤ) g q≠sb52 (l:ℤ) g ((l:ℤ)-(g:ℤ)-3,4) := by
    rcases card with t|t|t <;> subst q <;> geo54
  exact start.queen m diff r ne

#print axioms bothWest54
#print axioms rootWideEdge54
#print axioms rootRailCard54
end OMA.S_oeis_a225551.SolLower54
