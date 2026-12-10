import U109Deep
import U109Root
import U108Trade

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98 SolUpper104 SolUpper108
set_option linter.unnecessarySeqFocus false

theorem eastWithShared109 {t : ℕ} (big : 16≤t) (R : sharedRemainder109 t 4) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  apply eastRootBeforeNorth109 big
  intro d m
  have q := northApproach109 big (p:=4) (by decide)
    (commonFromRemainder109 big (by decide) R) (d:=d) (by rcases m with rfl|rfl <;> decide)
  simpa [Nat.sub_sub] using q

/-- The alternate proof of the left continuation uses the same
physical cut with p=3, not a transposition of the first black reply. -/
theorem leftWithShared109 {t : ℕ} (big : 16≤t) (R : sharedRemainder109 t 3) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  apply leftRootIfNorth104 big
  intro d m
  have q := northApproach109 big (p:=3) (by decide)
    (commonFromRemainder109 big (by decide) R) (d:=d) (by rcases m with rfl|rfl <;> decide)
  simpa using q

/-- Same three men in both reachability replays. The right one
allows one fewer White move. The two old failing prescribed
policies therefore fail a fortiori there, with clocks 11 and 8. -/
theorem sharedClock109 {a : ℕ} (big : 14≤a) :
    recutClock109 (4*(a:ℤ)+2) (2*(a:ℤ)+2) 3=6*a+2 ∧
    recutClock109 (4*(a:ℤ)+2) (2*(a:ℤ)+2) 4=6*a+1 ∧
    6*a+1-(6*a-10)=11 ∧ 6*a+1-(6*a-7)=8 ∧
    ¬ Win (8*a+7) 11 (2*(a:ℤ)-2,2*(a:ℤ)+3) (3,2) (0,1) ∧
    ¬ Win (8*a+7) 8 (2*(a:ℤ)-3,2*(a:ℤ)+2) (2,3) (1,0) := by
  refine ⟨by unfold recutClock109;omega,by unfold recutClock109;omega,
    by omega,by omega,?_ ,?_⟩
  · intro w
    exact highFixedLate108 big (liftBudget w (by decide))
  · intro w
    exact highSingleTradeLate108 big (liftBudget w (by decide))

#print axioms eastWithShared109
#print axioms leftWithShared109
#print axioms sharedClock109
end OMA.S_oeis_a225551.SolUpper109
