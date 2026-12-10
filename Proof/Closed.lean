import Entries
import Reach
import BaseChecks
namespace OMA.S_oeis_a225551.TimedHandoff
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem checked_bottom : FloorChecks := ⟨bottom_checks,landing_checks⟩

theorem interior_family (r : ℕ) (depth : 10 ≤ r) :
    let c := 5*r+1
    let n := 12*r+30
    let x := (c:ℤ)-3
    let t := c+2-r
    Win n (2*c+r-t) (x+1,(r:ℤ)+1) (c,r) (x,(r:ℤ)-2) :=
  unbounded_entry checked_bottom r depth
def SixEntry (n c r : ℕ) (i x y : ℤ) := 7 ≤ r ∧ i=x+1 ∧ y=(r:ℤ)-2 ∧
  (c:ℤ)≠x+2 ∧ 3*(r:ℤ)+3 ≤ x ∧ x+(3*r+3:ℤ) < n ∧ ((r:ℤ)-2)+(3*r+3:ℤ) < n

theorem deep_six_win {n c r : ℕ} {i x y : ℤ} (room : c+4 < n)
    (p : StraightTurn.Cell c r x y) (g : SixEntry n c r i x y) :
    Win n (3*r+1) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨depth,rfl,rfl,off,space⟩ := g
  exact inner_handoff checked_bottom x depth p off room space

theorem straight_residual {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t → 0 ≤ i → i < n →
      |i-x| ≤ 1 → StraightTurn.Cell c r x y → 2 ≤ x → ¬SixEntry n c r i x y →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply straight_except_side hc hr height room top
  intro t i x y clock early wi on lag p side late
  by_cases g : SixEntry n c r i x y
  · apply KnightRun.liftBudget (deep_six_win room p g)
    unfold SixEntry at g;unfold StraightTurn.Cell at p;omega
  · exact finish t i x y clock early wi on lag p side g late
theorem reachable_paid_on {n : ℕ} (r : ℕ) (hr : 7 ≤ r) (wide : 8*r+1 < n) :
    let c := 5*r+1
    let t := c+2-r
    let w := ((c:ℤ)-2,(r:ℤ)+1)
    let b := ((c:ℤ)-3,(r:ℤ)-2)
    Start n ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ∧
      Chase n c r t w b ∧ Win n (2*c+r-t) w (c,r) b := by
  dsimp only
  refine ⟨straight_start (by omega) (by omega) (by omega) (by omega),?_,?_⟩
  · have H := cycle_prefix (n:=n) (c:=5*r+1) (r:=r) (by omega) (by omega) (by omega)
      (2*r) (by omega)
    convert H using 1 <;> (first | omega | (simp [Prod.ext_iff] <;> omega))
  · apply KnightRun.liftBudget (deep_six_win (by omega) (by unfold StraightTurn.Cell;push_cast;omega)
      (by unfold SixEntry;push_cast;omega))
    omega

theorem reachable_paid (r : ℕ) (hr : 10 ≤ r) :
    let c := 5*r+1
    let n := 12*r+30
    let t := c+2-r
    let w := ((c:ℤ)-2,(r:ℤ)+1)
    let b := ((c:ℤ)-3,(r:ℤ)-2)
    Start n ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ∧
      Chase n c r t w b ∧ Win n (2*c+r-t) w (c,r) b := by
  dsimp only
  refine ⟨straight_start (by omega) (by omega) (by omega) (by omega),reachable_family r hr,?_⟩
  have h := interior_family r hr
  dsimp only at h
  convert h using 1 <;> (first | omega | (simp [Prod.ext_iff] <;> omega))
#print axioms reachable_paid_on
#print axioms reachable_paid
#print axioms deep_six_win
#print axioms straight_residual
#print axioms interior_family
end OMA.S_oeis_a225551.TimedHandoff
