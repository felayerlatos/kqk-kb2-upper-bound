import L52Break

namespace OMA.S_oeis_a225551.SolLower52
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50 SolLower51
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

local macro "reachGeo52" : tactic =>
  `(tactic| (simp [sb52,dp51,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
     abs_le,sideDist42,Eligible42] at * <;> omega))

theorem enterBrokenEdge52 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8) :
    let W := sb52 L g (-2,2)
    let oldQ := sb52 L g (1,4)
    let oldB := sb52 L g (0,1)
    let Q := sb52 L g (5,4)
    let B := sb52 L g (0,0)
    WMove n W oldQ oldB W Q ∧ BMove n W Q oldB B := by
  dsimp only
  constructor
  · right
    refine ⟨rfl,by reachGeo52,by reachGeo52,by reachGeo52,
      (1,0),by decide,4,by decide,by reachGeo52,?_⟩
    intro i h j same
    rcases same with hit|hit <;> reachGeo52
  · exact ⟨by reachGeo52,by reachGeo52,by reachGeo52,by reachGeo52,
      Or.inr (centre_not_attacked (by reachGeo52))⟩

/-- The broken-account probe has an actual path from the fixed
root, and exactly six white turns are left on the test clock.
The White Q choice leading to the probe is not asserted forced. -/
theorem rootBrokenEdge52 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (r8 : l=g+8) :
    let L : ℤ := l
    let n := 2*l+1
    let W := sb52 L g (-2,2)
    let Q := sb52 L g (5,4)
    let B := sb52 L g (0,0)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+3) 6 W Q B ∧
    ((l+g+9:ℕ):ℤ)+6=3*L-(g:ℤ)-1 ∧
    sideDist42 n .south W+sideDist42 n .south B=8 ∧
    SoleSouth52 n 6 W Q B := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have dif : (l:ℤ)=(g:ℤ)+8 := by omega
  have line := rootDelay51 l g even pos (by omega)
  have q : WMove (2*l+1) (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (3,1)) (dp51 (l:ℤ) g (0,0))
      (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (2,1)) := by
    right
    refine ⟨rfl,by reachGeo52,by reachGeo52,by reachGeo52,(-1,0),by decide,1,by decide,by reachGeo52,?_⟩
    intro i lo hi _
    omega
  have r1 := (delayFirstReply51 bd pos (by omega) (dp51 (l:ℤ) g (1,-1))).2 rfl
  have step := line.queen q (by reachGeo52) r1 (by reachGeo52)
  have k : WMove (2*l+1) (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (2,1)) (dp51 (l:ℤ) g (1,-1))
      (dp51 (l:ℤ) g (-1,-1)) (dp51 (l:ℤ) g (2,1)) :=
    Or.inl ⟨rfl,by reachGeo52,by reachGeo52,by reachGeo52,by reachGeo52,by reachGeo52⟩
  have r2 := (delayLastReply51 bd pos (by omega) (dp51 (l:ℤ) g (1,-2))).2 rfl
  have step2 := step.king k r2 (by reachGeo52)
  have eW : dp51 (l:ℤ) g (-1,-1)=sb52 (l:ℤ) g (-2,2) := by reachGeo52
  have eQ : dp51 (l:ℤ) g (2,1)=sb52 (l:ℤ) g (1,4) := by reachGeo52
  have eB : dp51 (l:ℤ) g (1,-2)=sb52 (l:ℤ) g (0,1) := by reachGeo52
  rw [eW,eQ,eB] at step2
  obtain ⟨q3,r3⟩ := enterBrokenEdge52 (g:=g) bd dif
  have final := step2.queen q3 (by reachGeo52) r3 (by reachGeo52)
  have kings : l+1+(g+1)+1=l+g+3 := by omega
  rw [kings] at final
  exact ⟨final,by omega,by reachGeo52,(eastOnBreak52 bd dif).2.2.2.2⟩

/-- On the same east-face probe with the original remaining clock,
ordinary East eligibility starts at L-g=8. The occupied-face
test separates it exactly at width 8, and no larger width. -/
theorem eastWindow52 {n g k : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (width : (g:ℤ)+8≤L)
    (clock : (k:ℤ)=2*(L-(g:ℤ))-10) :
    let W := sb52 L g (-2,2)
    let Q := loc45 L L (-(g:ℤ)-1)
    let B := sb52 L g (0,0)
    Eligible42 n k W B .east ∧
      (Face52 n k W Q B .east ↔ (g:ℤ)+9≤L) := by
  dsimp only
  have before : Eligible42 n k (sb52 L g (-2,2)) (sb52 L g (0,0)) .east := by reachGeo52
  refine ⟨before,?_⟩
  simp only [Face52,before,true_and]
  simp [sb52,loc45,sideDist42]
  omega

#print axioms enterBrokenEdge52
#print axioms rootBrokenEdge52
#print axioms eastWindow52
end OMA.S_oeis_a225551.SolLower52
