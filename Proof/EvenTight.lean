import TightTen
import KingFirst

namespace OMA.S_oeis_a225551.EvenTight
open KnightRun Shared SouthTurn
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

/-- The two siblings have the same black file. On the next white move
the queen uses that file plus two and the observed black rank plus one. -/
theorem siblings {n : ℕ} (t y : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (rank : y=t-1 ∨ y=t) :
    Win n (2*n-3-n/2-3) (2,2) (t+2,t+1) (t-1,y) := by
  let k:=2*n-3-n/2-4
  have rays : Replies (t+2) (t+1) (t-1,y) := by
    simp [Replies,Prod.ext_iff];omega
  have mv:=remount (n:=n) (by omega) rays (by omega)
  rw [show t-1+2=t+1 by omega] at mv
  have tail : After n k (2,2) (t+1,y+1) (t-1,y) := by
    by_cases big : 11<n
    · have p:=WestClock.descent big k (t+1) (y+1) (by omega) (by dsimp [k];omega)
      simpa only [show t+1-2=t-1 by omega,add_sub_cancel_right] using p
    · have dim : n=10 := by omega
      have mid : t=5 := by omega
      subst n;subst t
      rcases rank with rfl|rfl
      · exact ten5
      · exact ten6
  rw [show 2*n-3-n/2-3=k+1 by dsimp [k];omega]
  exact ⟨_,_,mv,tail⟩

/-- White to move at the shared tight second-turn exit. All black responses
to Kc3 are discharged. The third sibling uses the previous evenFourth tree. -/
theorem tight {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t,t) := by
  apply WestClock.twoRemaining t even size
  rintro z (rfl|rfl)
  · exact siblings t t even size (Or.inr rfl)
  · exact siblings t (t-1) even size (Or.inl rfl)

/-- At the previous white turn Kb2 leaves just these two distinct obligations. -/
theorem sharedCut {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (other : ∀ z : Sq, z=(t-2,t) ∨ z=(t-1,t-1) →
      Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t) := by
  have mid : (((n+1)/2:ℕ):ℤ)=t := by omega
  have h:=TurnSupport.kingFirst (n:=n) (by omega)
  dsimp only at h
  rw [mid] at h
  apply h
  intro z shape skip
  rcases shape with eq|eq|eq|eq
  · exact False.elim (skip ⟨by omega,eq⟩)
  · exact other _ (Or.inl eq)
  · exact other _ (Or.inr eq)
  · subst z;exact tight t even size

/-- At each of the two original roots, preserve its own unshared first replies. -/
theorem roots {n : ℕ} (t e : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) (offset : e=0 ∨ e=1)
    (first : ∀ b, CenterEntry.FarReply t e b → b≠(t-1,t) →
      Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) b)
    (second : ∀ z : Sq, z=(t-2,t) ∨ z=(t-1,t-1) →
      Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Start n (0,0) (1,0) (t,t+e) ∧ Win n (2*n-3-n/2) (0,0) (1,0) (t,t+e) := by
  have h:=CenterEntry.farCut (n:=n) (by omega) e offset
  dsimp only at h
  rw [show (((n+1)/2:ℕ):ℤ)=t by omega] at h
  refine ⟨h.1,h.2 ?_⟩
  intro z hz
  by_cases eq : z=(t-1,t)
  · subst z;exact sharedCut t even size second
  · exact first _ hz eq

#print axioms siblings
#print axioms tight
#print axioms sharedCut
#print axioms roots
end OMA.S_oeis_a225551.EvenTight
