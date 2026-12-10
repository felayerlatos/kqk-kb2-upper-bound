import L55Witness

namespace OMA.S_oeis_a225551.SolLower56
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

def Upper56 (L : ℤ) (g : ℕ) (w : P45) : Prop := (sb52 L g (0,3)).2≤w.2
def ClearRank56 (L : ℤ) (g : ℕ) (w : P45) : Prop := (sb52 L g (0,2)).2≤w.2
def LiftBand56 (z : ℤ) : Prop := z≤ -3 ∨ 2≤z
def excess56 (n : ℕ) (a : Side42) (k : ℤ) (b : P45) : ℤ := k-sideDist42 n a b

local macro "geo56" : tactic =>
  `(tactic| (simp [Upper56,ClearRank56,LiftBand56,excess56,chaseW55,sb52,loc45,
    DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

/-- Legal king switch (as opposed to the vacuous king unchanged
branch of a queen move): the new King stays at or above rank 2. -/
theorem switchRank56 {n g : ℕ} {L : ℤ} {w q b U : P45}
    (high : Upper56 L g w) (different : U≠w)
    (m : WMove n w q b U q) : ClearRank56 L g U := by
  have hop := (kingAhead53 m different).2.1
  geo56

/-- Reserve a rank of space before seeing whether the White
King will follow the sealing Queen. The intended Queen is
on the vacated file, in a height band clear of the lower seat. -/
theorem lowerSeat56 {n g : ℕ} {L c z : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (high : Upper56 L g w) (band : LiftBand56 z) :
    BMove n w (sb52 L g (c+1,z)) (sb52 L g (c+1,0)) (sb52 L g (c,-1)) := by
  exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩

theorem liftAfterKing56 {n g : ℕ} {L c z : ℤ} {U : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (high : ClearRank56 L g U) (band : LiftBand56 z) :
    BMove n U (sb52 L g (c+1,z)) (sb52 L g (c,-1)) (sb52 L g (c,0)) := by
  exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩

/-- No earlier knowledge of the next White move is used:
the low reply is fixed before the King switch. Compared
to the clock before the seal, the two rounds take three
East excess units and two South units. -/
theorem prepareThenKing56 {n g : ℕ} {L c z k : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (high : Upper56 L g w) (band : LiftBand56 z) :
    let Q := sb52 L g (c+1,z)
    let B := sb52 L g (c+1,0)
    let low := sb52 L g (c,-1)
    let F := sb52 L g (c,0)
    BMove n w Q B low ∧
    ∀ U, U≠w → WMove n w Q low U Q →
      BMove n U Q low F ∧
      excess56 n .east (k-2) F=excess56 n .east k B-3 ∧
      excess56 n .south (k-2) F=excess56 n .south k B-2 := by
  dsimp only
  refine ⟨lowerSeat56 bd wide xmin xmax high band,?_⟩
  intro U diff m
  exact ⟨liftAfterKing56 bd wide xmin xmax (switchRank56 high diff m) band,by geo56,by geo56⟩

/-- If White reseals rather than switching to the King,
the same low seat can also buy its rank back: capture
is unnecessary for the far queen placements. -/
theorem lowReseal56 {n g : ℕ} {L c z : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (high : ClearRank56 L g w) (band : AboveOrBelow55 z) :
    BMove n w (sb52 L g (c,z)) (sb52 L g (c,-1)) (sb52 L g (c-1,0)) := by
  unfold AboveOrBelow55 at band
  exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩

#print axioms prepareThenKing56
#print axioms lowReseal56
end OMA.S_oeis_a225551.SolLower56

