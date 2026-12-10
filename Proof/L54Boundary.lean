import L54Reach

namespace OMA.S_oeis_a225551.SolLower54
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53
open private sameFile52 from L52Face
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

local macro "geo54" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

/-- Returning immediately on the original clock leaves the
East candidate exactly when r≥10. This is a statement about
the clock screen, not a winning-mate claim. -/
theorem earlyFaces54 {n g k : ℕ} {L : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (card : RailCard54 (L-(g:ℤ)) q)
    (clk : (k:ℤ)=2*(L-(g:ℤ))-12) :
    let W := sb52 L g (-1,3)
    let Q := sb52 L g q
    let B := sb52 L g (0,0)
    (Face52 n k W Q B .east ↔ (g:ℤ)+10≤L) ∧ Face52 n k W Q B .south := by
  dsimp only
  have fixedX : q.1= -1 := by rcases card with a|a|a <;> rw [a]
  constructor
  · unfold Face52
    geo54
  · refine ⟨by geo54,Or.inl ?_⟩
    rcases card with a|a|a <;> rw [a] <;> geo54

theorem rootEarlyClock54 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+9≤l)
    {q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q) :
    let L : ℤ := l
    let n := 2*l+1
    let k := 2*(l-g)-12
    let W := sb52 L g (-1,3)
    let Q := sb52 L g q
    let B := sb52 L g (0,0)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+4) 7 W Q B ∧
    (((l+g+11:ℕ):ℤ)+(k:ℤ)=3*L-(g:ℤ)-1) ∧
    (Face52 n k W Q B .east ↔ g+10≤l) ∧ Face52 n k W Q B .south := by
  dsimp only
  have b : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  obtain ⟨root,_,_⟩ := rootHighRail54 l g even pos wide card 0
  obtain ⟨ec,sc⟩ := earlyFaces54 (k:=2*(l-g)-12) b (by omega) card (by omega)
  exact ⟨by simpa [phase54] using root,by omega,ec.trans (by omega),sc⟩

/-- From the early return White can occupy the flank of the
north rail. The indicated downward move is legal for all
three queen cards, but is not a repeat of the two-site rule. -/
theorem earlyKingBreak54 {n g : ℕ} {L : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (card : RailCard54 (L-(g:ℤ)) q) :
    let W := sb52 L g (-1,3)
    let U := sb52 L g (0,2)
    let Q := sb52 L g q
    let B := sb52 L g (0,0)
    WMove n W Q B U Q ∧
    ¬BMove n U Q B (sb52 L g (0,1)) ∧ BMove n U Q B (sb52 L g (0,-1)) := by
  dsimp only
  have x : q.1= -1 := by rcases card with a|a|a <;> rw [a]
  refine ⟨Or.inl ⟨rfl,by geo54,by geo54,by geo54,by geo54,by geo54⟩,?_,?_⟩
  · intro m
    exact m.2.2.2.1 (by geo54)
  · have off : ¬DefenseLine (sb52 L g q) (sb52 L g (0,-1)) := by
      rcases card with a|a|a <;> rw [a] <;> geo54
    exact ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked off)⟩

theorem afterDropEast54 {n g k : ℕ} {L : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (card : RailCard54 (L-(g:ℤ)) q)
    (clk : (k:ℤ)=2*(L-(g:ℤ))-13) :
    Face52 n k (sb52 L g (0,2)) (sb52 L g q) (sb52 L g (0,-1)) .east ↔ (g:ℤ)+11≤L := by
  have x : q.1= -1 := by rcases card with a|a|a <;> rw [a]
  unfold Face52
  geo54

/-- A different exit destroys the ray guard rather than King
separation. White can check on the file while staying high. -/
theorem earlyQueenBreak54 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) :
    let W := sb52 L g (-1,3)
    let B := sb52 L g (0,0)
    let Q := sb52 L g (0,3)
    WMove n W (sb52 L g (-1,4)) B W Q ∧
    ¬BMove n W Q B (sb52 L g (0,1)) ∧ BMove n W Q B (sb52 L g (-1,0)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · right
    refine ⟨rfl,by geo54,by geo54,by geo54,(1,-1),by decide,1,by decide,by geo54,?_⟩
    intro i lo hi hit
    omega
  · intro m
    have nc : sb52 L g (0,1)≠sb52 L g (0,3) := by geo54
    exact (m.2.2.2.2.resolve_left nc)
      (sameFile52 nc.symm (by geo54) (by geo54))
  · exact ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked (by geo54))⟩

#print axioms rootEarlyClock54
#print axioms earlyKingBreak54
#print axioms afterDropEast54
#print axioms earlyQueenBreak54
end OMA.S_oeis_a225551.SolLower54
