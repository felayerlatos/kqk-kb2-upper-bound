import TurnChecks
import Paid
namespace OMA.S_oeis_a225551.AlignedHandoff
open TimedHandoff StraightTurn KnightRun
open EdgeBridge (After offset tr up)

/-- One paid queen step covers all four replies. Signed constants measure
joint improvement in time and clearance before reusing the directional descent. -/
theorem aligned_turn {n c r k : ℕ} {x : ℤ} (file : (c:ℤ)-x=2)
    (p : Cell c r x ((r:ℤ)-1)) (room : c+4 < n) (rank : r < n)
    (fit : FitsCut n k x ((r:ℤ)-1) entryLimits) :
    Win n k (x,(r:ℤ)+1) (c,r) (x,(r:ℤ)-1) := by
  have space : 1 ≤ x ∧ x+1 < n ∧ 1 ≤ (r:ℤ)-1 ∧ ((r:ℤ)-1)+1 < n := by
    simp only [FitsCut,entryLimits] at fit;omega
  have h := pay_replies turn fit space initial_arcs
    (by intro j hj X Y f;exact turn_sound turn nTurn turns_checked (k-1) j hj X Y f)
  have aft : After n (k-1) (x,(r:ℤ)+1) (x+3,r) (x,(r:ℤ)-1) := by
    convert h using 1 <;> simp [offset,tr,up,Prod.ext_iff] <;> omega
  have win := plant (by omega) p (m:=3) (by omega) (Or.inr rfl) aft (by omega)
  exact liftBudget win (by simp only [FitsCut,entryLimits] at fit;omega)

/-- Both actual timings of the aligned m=3 entry. The late case pays the bound exactly. -/
theorem aligned_reachable_paid {n c r : ℕ} (deep : 19 ≤ r) (height : c ≤ r ∧ r ≤ c+1)
    (wide : c+r+6 < n) :
    Chase n c r 2 ((c:ℤ)-2,(r:ℤ)+1) ((c:ℤ)-2,(r:ℤ)-1) ∧
    Win n (3*r-4) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ∧
    3*r-4 ≤ 2*c+r-2 := by
  have rel := actually_aligned_two (c:=c) (r:=r) (by omega) height
  have pre := relative_chase (n:=n) (by omega) (by omega) (by omega) (by omega) rel
  refine ⟨?_,?_,by omega⟩
  · convert pre using 1 <;> simp [high,Prod.ext_iff] <;> omega
  · apply aligned_turn (by omega) (by unfold Cell;omega) (by omega) (by omega)
    simp only [FitsCut,entryLimits]
    omega

def FourEntry (c r n : ℕ) (i x y : ℤ) := i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ 19 ≤ r ∧ c+r+6 < n

theorem straight_remaining {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → 2 ≤ x → ¬SixEntry n c r i x y →
      Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      ¬Paid n c r t i x y → ¬FourEntry c r n i x y →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply straight_classified hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid
  by_cases focused : FourEntry c r n i x y
  · obtain ⟨eq,dy,dx,rlo,wide⟩ := focused
    have tt := aligned_only_two (by omega) hr rel (by omega) dx dy
    have H := aligned_reachable_paid (n:=n) (c:=c) rlo (by omega) wide
    rw [show i=(c:ℤ)-2 by omega,show x=(c:ℤ)-2 by omega,show y=(r:ℤ)-1 by omega,tt]
    exact liftBudget H.2.1 H.2.2
  · exact finish t i x y clock early wi on lag p side six rel late paid focused
#print axioms aligned_reachable_paid
#print axioms straight_remaining
end OMA.S_oeis_a225551.AlignedHandoff
