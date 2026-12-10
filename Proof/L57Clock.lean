import L56Barrier
import L56Entry
import L55Witness

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
open private sameFile52 from L52Face
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000

local macro "geo57" : tactic =>
  `(tactic| (simp [chaseW55,chaseB55,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

def east57 (n : ℕ) (k : ℤ) (b : P45) := k-sideDist42 n .east b
def south57 (n : ℕ) (k : ℤ) (b : P45) := k-sideDist42 n .south b
/-- Signed King reserve for reaching normal distance two by
the last white turn. This is a necessary approach clock, not a
certificate that a given tangential escort square is attainable. -/
def escort57 (n : ℕ) (k : ℤ) (w : P45) := k+1-sideDist42 n .south w

/-- Every number is read on the same legal reply. The last bound
expresses exactly how a stationary King pays for a single lost rank. -/
theorem clockDelta57 {n : ℕ} {k : ℤ} {w q b U Q f : P45}
    (m : WMove n w q b U Q) (rep : BMove n U Q b f) :
    east57 n (k-1) f-east57 n k b=f.1-b.1-1 ∧
    south57 n (k-1) f-south57 n k b=b.2-f.2-1 ∧
    escort57 n (k-1) U-escort57 n k w=w.2-U.2-1 ∧
    b.2-f.2≤1 ∧ w.2-U.2≤1 ∧
    (U=w → b.2-f.2≤escort57 n k w-escort57 n (k-1) U) := by
  have hb := (abs_le.mp (kingSide42 (n:=n) .south rep.2.1)).2
  have hw := whiteSide42 .south m
  unfold east57 south57 escort57
  simp only [sideDist42] at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,by intro h; rw [h];omega⟩

/-- Once the other faces have been retired by the same line,
either of the two balances closes the budget. -/
theorem retireSouth57 {n k : ℕ} {w q b : P45}
    (nn : 2≤n) (st : Start n w q b) (only : SoleSouth52 n k w q b)
    (cut : south57 n k b≤0 ∨ escort57 n k w<0) :
    ¬Win n k w q b := by
  intro win
  obtain ⟨a,h⟩ := hasFace52 nn st win
  have he := only a h
  subst a
  have bb := h.1.1
  have ww := h.1.2
  unfold south57 escort57 at cut
  omega

/-- The sum-of-work interface for a candidate killing face.
If Black's range on that face expands by at most one per
preparatory queen move, the first additive term is forced.
The second is the distinct King work, and final mate spends
another white turn. No final edge is preassigned. -/
theorem rangeClock57 {k p j D d : ℤ}
    (face : D≤p) (king : d-2≤j) (mate : p+j+1≤k) :
    D+d-1≤k := by omega

theorem contactRoot57 (l g : ℕ) (par : l%2=0) (gp : 1≤g) (wide : g+10≤l) :
    let L : ℤ := l
    let n := 2*l+1
    let w := sb52 L g (-2,2)
    let q := sb52 L g (-1,2)
    let b := sb52 L g (-2,0)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+5) 9 w q b ∧ Start n w q b ∧
    (((l+g+14:ℕ):ℤ)+(2*((l:ℤ)-(g:ℤ))-15)=3*L-(g:ℤ)-1) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have rr : (g:ℤ)+10≤(l:ℤ) := by omega
  have card : RailCard54 ((l:ℤ)-(g:ℤ)) (-1,4) := Or.inr (Or.inl rfl)
  have path : FileChase55 (2*l+1) (l:ℤ) g (sb52 (l:ℤ) g (-1,4)) 1
      (sb52 (l:ℤ) g (0,3)) := by
    simpa [canonQ55] using (canonChase55 1 bd rr (by omega))
  have sealing : WMove (2*l+1) (chaseW55 l g) (sb52 l g (0,3)) (chaseB55 l g 1)
      (chaseW55 l g) (sb52 l g (-1,2)) := by
    right
    refine ⟨rfl,by geo57,by geo57,
      by simp [chaseB55];geo57,(-1,-1),by decide,1,by decide,by geo57,?_⟩
    intro i hi ho h
    omega
  have k : WMove (2*l+1) (chaseW55 l g) (sb52 l g (-1,2)) (sb52 l g (-2,-1))
      (sb52 l g (-2,2)) (sb52 l g (-1,2)) := by
    exact Or.inl ⟨rfl,by geo57,by geo57,by geo57,by geo57,by geo57⟩
  have ne : sb52 (l:ℤ) g (-2,2)≠chaseW55 l g := by geo57
  have band : LiftBand56 (2:ℤ) := by simp [LiftBand56]
  have v := rootLastSealLift56 l g 1 par gp wide (by omega) (by omega)
     card path (d:=0) (z:=2) (by decide) (by decide) band (by omega) (U:=sb52 (l:ℤ) g (-2,2))
  obtain ⟨_,_,line,st,_⟩ := v sealing ne k
  exact ⟨line,st,by omega⟩

#print axioms clockDelta57
#print axioms retireSouth57
#print axioms contactRoot57
end OMA.S_oeis_a225551.SolLower57


