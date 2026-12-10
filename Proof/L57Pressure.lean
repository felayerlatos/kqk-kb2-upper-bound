import L57Phase

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
open private sameFile52 from L52Face
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000

local macro "geo57" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42,Face52,Eligible42] at * <;> omega))

/-- The earliest tested late switch out of the recovered lane.
Both replies are unique in the respective rounds: one Queen
turn can again give two ranks, despite the previous recovery. -/
theorem laneBreak57 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L) :
    let W := sb52 L g (-4,-2)
    let U := sb52 L g (-3,-3)
    let Q := sb52 L g (0,-1)
    let B := sb52 L g (-2,-2)
    let F := sb52 L g (-1,-3)
    let G := sb52 L g (-1,-4)
    WMove n W (sb52 L g (-4,-1)) B W Q ∧ (∀ f, BMove n W Q B f ↔ f=F) ∧
    WMove n W Q F U Q ∧ (∀ f, BMove n U Q F f ↔ f=G) := by
  dsimp only
  let Q := sb52 L g (0,-1)
  let W := sb52 L g (-4,-2)
  let U := sb52 L g (-3,-3)
  let B := sb52 L g (-2,-2)
  let F := sb52 L g (-1,-3)
  let G := sb52 L g (-1,-4)
  have legalQ : WMove n W (sb52 L g (-4,-1)) B W Q := by
    right
    refine ⟨rfl,by dsimp [Q];geo57,by dsimp [Q,W];geo57,
      by dsimp [Q,B];geo57,(1,0),by decide,4,by decide,by dsimp [Q];geo57,?_⟩
    intro i lo hi e
    rcases e with e|e <;> dsimp [W,B] at e <;> geo57
  have legalK : WMove n W Q F U Q :=
    Or.inl ⟨rfl,by dsimp [U];geo57,by dsimp [W,U];geo57,by dsimp [U,Q];geo57,
      by dsimp [U,F];geo57,by dsimp [U,F];geo57⟩
  have rf : BMove n W Q B F := by
    dsimp [W,Q,B,F]
    exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  have rg : BMove n U Q F G := by
    dsimp [U,Q,F,G]
    exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩
  refine ⟨legalQ,fun f=>⟨?_,fun e=>e.symm ▸ rf⟩,legalK,fun f=>⟨?_,fun e=>e.symm ▸ rg⟩⟩
  · change BMove n W Q B f → f=F
    intro rep
    have hop := rep.2.1
    have sep := rep.2.2.2.1
    have neq : f≠Q := by dsimp [Q,B] at *;geo57
    have clear := rep.2.2.2.2.resolve_left neq
    have notrow : f.2≠Q.2 := by
      intro row
      exact clear (sameRow49 neq.symm row.symm (by dsimp [Q,W];geo57))
    have xx : f.1≠(sb52 L g (-3,-2)).1 := by
      intro hf
      exact sep (by dsimp [Q,W,B] at *;geo57)
    have cand : f=F ∨ f=sb52 L g (-1,-2) ∨ f=sb52 L g (-2,-3) := by
      dsimp [F,Q,B] at *;geo57
    rcases cand with e|e|e
    · exact e
    · rw [e] at clear
      exact (clear (nearQueen46 (by dsimp [Q];geo57))).elim
    · rw [e] at clear
      apply (clear ?_).elim
      refine ⟨(-1,-1),by decide,2,by decide,by dsimp [Q];geo57,?_⟩
      intro i lo hi eq
      dsimp [Q,W] at *
      geo57
  · change BMove n U Q F f → f=G
    intro rep
    have hop := rep.2.1
    have sep := rep.2.2.2.1
    have neq : f≠Q := by dsimp [Q,F] at *;geo57
    have clear := rep.2.2.2.2.resolve_left neq
    have notfile : f.1≠Q.1 := by
      intro f1
      exact clear (sameFile52 neq.symm f1.symm (by dsimp [Q,U];geo57))
    have noleft : f.1≠(sb52 L g (-2,-3)).1 := by
      intro fx
      exact sep (by dsimp [U,F] at *;geo57)
    have cand : f=G ∨ f=sb52 L g (-1,-2) := by dsimp [F,G,Q] at *;geo57
    rcases cand with e|e
    · exact e
    · rw [e] at clear
      exact (clear (nearQueen46 (by dsimp [Q];geo57))).elim

/-- At the preceding black decision, the same-rank eastern
reply prevents this precise queen switch by making it
capturable. No speculative later white move is needed
to make the earlier reply legal. -/
theorem laneEarlier57 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L) :
    let w := sb52 L g (-4,-2)
    let q := sb52 L g (-4,-1)
    let b := sb52 L g (-1,-2)
    let f := sb52 L g (0,-2)
    let Q := sb52 L g (0,-1)
    BMove n w q b f ∧ BMove n w Q f Q ∧ f.2=b.2 := by
  dsimp only
  exact ⟨⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩,
    ⟨by geo57,by geo57,by geo57,by geo57,Or.inl rfl⟩,rfl⟩

/-- The alternative leaves two more points of raw East
black surplus, but does not re-open an eliminated face:
White's East approach time gives the same threshold 21. -/
theorem laneEarlierFaces57 {n g k : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L)
    (clk : (k:ℤ)=2*(L-(g:ℤ))-21) :
    let w := sb52 L g (-4,-2)
    let q := sb52 L g (-4,-1)
    let a := sb52 L g (0,-2)
    let b := sb52 L g (-2,-2)
    (Face52 n k w q a .east ↔ 21≤L-(g:ℤ)) ∧
    (Face52 n k w q b .east ↔ 21≤L-(g:ℤ)) ∧
    ∀ side, Face52 n k w q a side → Face52 n k w q b side := by
  dsimp only
  refine ⟨by geo57,by geo57,?_⟩
  intro s f
  cases s <;> geo57

#print axioms laneBreak57
#print axioms laneEarlier57
#print axioms laneEarlierFaces57
end OMA.S_oeis_a225551.SolLower57
