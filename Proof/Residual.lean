import Balanced
import Corners
namespace OMA.S_oeis_a225551.NarrowHandoff
open TimedHandoff StraightTurn KnightRun AlignedHandoff

def Covered (n c r : ℕ) : Prop :=
  (17 ≤ n-c ∧ (n-c)+14 ≤ r) ∨ (19 ≤ n-r ∧ (n-c)+4 ≤ r) ∨
  (23 ≤ c ∧ r ≤ (n-c)+3) ∨ (n=c+2 ∧ r=c) ∨ n=c+3 ∨ n=c+4 ∨ (n=c+6 ∧ r=c+1)

theorem covered_paid {n c r : ℕ} (hc : 11 ≤ c) (height : c ≤ r ∧ r ≤ c+1)
    (onboard : c+2 ≤ n) (region : Covered n c r) :
    Win n (2*c+r-2) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  have width : n=c+(n-c) := by omega
  rcases region with right|top|left|⟨two,rfl⟩|three|four|⟨six,rfl⟩
  · obtain ⟨w,p⟩ := narrow_paid width height right.1 right.2;exact liftBudget w p
  · obtain ⟨w,p⟩ := toward_top width height top.1 top.2;exact liftBudget w p
  · obtain ⟨w,p⟩ := toward_left width height left.1 left.2;exact liftBudget w p
  · exact liftBudget (width_two two (by omega)) (by omega)
  · exact liftBudget (min_width three (by omega) (by omega)) (by omega)
  · exact liftBudget (width_four four (by omega) (by omega)) (by omega)
  · convert liftBudget (width_six_late six (by omega)) (show 16 ≤ 2*c+(c+1)-2 by omega) using 1 <;>
      simp [Prod.ext_iff] <;> omega

/-- Keep the old residual hypotheses and remove precisely the newly paid aligned exits. -/
theorem straight_remaining {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → 2 ≤ x → ¬SixEntry n c r i x y →
      Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      ¬Paid n c r t i x y → ¬FourEntry c r n i x y →
      ¬(i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ Covered n c r) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply AlignedHandoff.straight_remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide
  by_cases h : i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ Covered n c r
  · obtain ⟨eq,dy,dx,zone⟩ := h
    have tt := aligned_only_two (by omega) hr rel (by omega) dx dy
    rw [show i=(c:ℤ)-2 by omega,show x=(c:ℤ)-2 by omega,show y=(r:ℤ)-1 by omega,tt]
    exact covered_paid hc (by omega) (by omega) zone
  · exact finish t i x y clock early wi on lag p side six rel late paid wide h
#print axioms covered_paid
#print axioms straight_remaining
end OMA.S_oeis_a225551.NarrowHandoff
