import Routes
import SkewResult
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun Upstream Delayed
/-- One legal history enters the new full-reply strategy for every d ≥ 40,
already with zero saved diagonal moves. The clock is the Start's own target. -/
theorem paidWitness {d h : ℕ} (large : 40 ≤ d) (height : h ≤ 3*d-2) :
    let m:=3*d-2
    let n:=dim m h
    let A0:=A m h
    ∃ c r, min c r=2*d ∧ max c r=3*d ∧
      Start n (pair (A0+1) (A0+1)) (pair (m+1) (m+2)) (pair m m) ∧
      Seen n (pair (A0+1) (A0+1)) (pair (m+1) (m+2)) (pair m m) (2*d+4+3*h)
        (pair (2*d+1) (2*d+1)) (pair c r) (turnB c r) ∧
      Win n (7*d+1) (pair (2*d+1) (2*d+1)) (pair c r) (turnB c r) ∧
      (2*d+4+3*h)+(7*d+1)=target n := by
  dsimp only
  obtain ⟨c,r,geom,_,arr,_⟩ := @witness (3*d-2) h 0 (d-1) height (by omega)
  have s : min c r=2*d := by omega
  have L : max c r=3*d := by omega
  have win := @skew (dim (3*d-2) h) c r 0 (by omega) (by omega) (by unfold dim;omega)
  dsimp only at win
  refine ⟨c,r,s,L,(original (m:=3*d-2) (by omega) height).1,?_,?_,by unfold target dim;omega⟩
  · have es : 3*d-2+1-0-(d-1)=2*d := by omega
    rw [es] at arr
    have et : 1+(A (3*d-2) h-(2*d+1))+(0+(d-1))=2*d+4+3*h := by unfold A;omega
    rw [et] at arr
    exact arr
  · rw [s] at win
    have bill : 2*d+1+c+r+0=7*d+1 := by omega
    rw [bill] at win
    exact win
/-- The 10+3h diagnostic is a path from the specified Start; its suffix is
forced against every legal reply in the true remaining budget. -/
theorem gapThreePaid {m h : ℕ} (large : 16 ≤ m) (height : h ≤ m) :
    ∃ c r, ((c=m-1 ∧ r=m+2) ∨ (c=m+2 ∧ r=m-1)) ∧
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (10+3*h) (pair m m) (pair c r) (turnB c r) ∧
      Win (dim m h) (3*m+1) (pair m m) (pair c r) (turnB c r) ∧
      (10+3*h)+(3*m+1)=target (dim m h) := by
  obtain ⟨c,r,shape,_,seen,clock⟩ := SquareCrossing.gap_three_reached large height
  have win := @gapThree (dim m h) c r (by omega) (by omega) (by unfold dim;omega)
  dsimp only at win
  rw [show min c r+1=m by omega] at win
  rw [show m+c+r=3*m+1 by omega] at win
  exact ⟨c,r,shape,seen,win,clock⟩
#print axioms below_cage
#print axioms chase
#print axioms allPosts
#print axioms snap
#print axioms skew
#print axioms remaining
#print axioms earliestFour
#print axioms witness
#print axioms gapThreePaid
#print axioms paidWitness
end OMA.S_oeis_a225551.SkewPursuit