import Square
import Replies
namespace OMA.S_oeis_a225551.DiagonalRoot
open KnightRun Shared
open private crossed from EastReply
set_option linter.unnecessarySeqFocus false

theorem lastReply {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t-1) := by
  apply southwestCut t even size
  rintro z (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact inner t even size
  · exact TurnSupport.evenSouthwest size even
  · have h:=EvenShared.b2 t t (t+1) (Or.inl even) size (Or.inl ⟨rfl,rfl⟩)
    simpa only [add_sub_cancel_right] using h
  · exact square t even size
  · exact crossed t even size
  · exact EvenTight.tight t even size

/-- The actual root, with all first replies discharged. -/
theorem original {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Start n (0,0) (1,0) (t,t) ∧ Win n (2*n-3-n/2) (0,0) (1,0) (t,t) :=
  EvenShared.diagonalRoot t even size (lastReply t even size)

/-- Uniform Kb2 on the remaining first replies of the offset root. -/
def Remaining (t : ℤ) (z : Sq) :=
  z=(t+1,t-1) ∨ upperWestCells t z ∨ upperCells t z

theorem offsetRoot {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (tail : ∀ z, Remaining t z → Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Start n (0,0) (1,0) (t,t+1) ∧ Win n (2*n-3-n/2) (0,0) (1,0) (t,t+1) := by
  apply EvenShared.roots t 1 even size (Or.inr rfl)
  intro z possible fresh
  rcases possible with h|⟨never,_⟩|⟨_,h|h|h⟩
  · exact False.elim (fresh h)
  · omega
  · subst z;exact upperWestCut t even size (fun b hb => tail b (Or.inr (Or.inl hb)))
  · subst z;apply middleCut t even size
    rintro b (rfl|rfl|rfl)
    · have p:=EvenShared.b2 t (t+1) t (Or.inl even) size (Or.inr ⟨rfl,rfl⟩)
      rwa [show t+1-2=t-1 by omega] at p
    · exact square t even size
    · exact tail _ (Or.inl rfl)
  · subst z;exact upperCut t even size (fun b hb => tail b (Or.inr (Or.inr hb)))

#print axioms lastReply
#print axioms original
#print axioms offsetRoot
end OMA.S_oeis_a225551.DiagonalRoot
