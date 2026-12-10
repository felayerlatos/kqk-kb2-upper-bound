import SmallData
namespace OMA.S_oeis_a225551.SquareCrossing
open KnightRun Upstream Delayed KeeperDescent
open EdgeBridge (offset tr up)
set_option maxHeartbeats 1000000

theorem square {n s : ℕ} (size : 17 ≤ s) (board : 2*(s-1)+9 ≤ n) :
    Win n (3*s+1) (pair (s+1) (s+1)) (pair s s) (turnB s s) := by
  have h := @root0 (s-1) n (by omega) board
  convert h using 1 <;> simp [shift,offset,tr,up,pair,turnB,Prod.ext_iff] <;> omega

theorem gapTwo {n c r : ℕ} (size : 16 ≤ min c r) (two : c+2=r ∨ r+2=c)
    (board : 2*min c r+9 ≤ n) :
    let a := min c r+1
    Win n (a+c+r) (pair a a) (pair c r) (turnB c r) := by
  dsimp only
  rcases two with e|e
  · have h := @root1 c n (by omega) (by omega)
    convert h using 1 <;> simp [shift,offset,tr,up,pair,turnB,Prod.ext_iff] <;> omega
  · have h := @root2 r n (by omega) (by omega)
    convert h using 1 <;> simp [shift,offset,tr,up,pair,turnB,Prod.ext_iff] <;> omega

theorem square_clock {m h : ℕ} (hm : 16 ≤ m) :
    Win (dim m h) (3*m+4) (pair (m+2) (m+2)) (pair (m+1) (m+1)) (turnB (m+1) (m+1)) ∧
    (7+3*h)+(3*m+4)=target (dim m h) := by
  have sq := @square (dim m h) (m+1) (by omega) (by unfold dim;omega)
  exact ⟨by convert sq using 1;omega,by unfold target dim;omega⟩

/-- Outside the checked rectangle, every difference at most two is now paid. -/
theorem remaining {m h : ℕ} (hm : 1 ≤ m) (hh : h ≤ m)
    (finish : ∀ a c r K U D : ℕ, Pre m (A m h) a c r K U D →
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (1+K+U) (pair a a) (pair c r) (turnB c r) →
      a=min c r+1 → D+10 < min c r → 18 ≤ max c r → min c r+3 ≤ max c r →
      (1+K+U)+(a+c+r+D)=target (dim m h) →
      Win (dim m h) (a+c+r+D) (pair a a) (pair c r) (turnB c r)) :
    Win (dim m h) (target (dim m h)) (pair (A m h+1) (A m h+1))
      (pair (m+1) (m+2)) (pair m m) := by
  apply KeeperDescent.original_remaining hm hh
  intro a c r K U D path seen hc hr stop costly _ outside account
  have wid := widths path
  by_cases sm : max c r ≤ 17
  · have h := @smallBand c r (by omega) (by omega) (dim m h) (by unfold minimumBoard dim;omega)
    rw [← stop] at h
    exact liftBudget h (by omega)
  by_cases apart : min c r+3 ≤ max c r
  · exact finish a c r K U D path seen stop costly (by omega) apart account
  by_cases equal : c=r
  · subst r
    have h := @square (dim m h) c (by omega) (by unfold dim;omega)
    have e : a=c+1 := by omega
    rw [e]
    exact liftBudget h (by omega)
  · have h := @gapTwo (dim m h) c r (by omega) (by omega) (by unfold dim;omega)
    dsimp only at h
    rw [← stop] at h
    exact liftBudget h (by omega)

theorem original_through_15 {m h : ℕ} (hm : 1 ≤ m) (small : m ≤ 15) (hh : h ≤ m) :
    Start (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m) ∧
    Win (dim m h) (target (dim m h)) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m) := by
  refine ⟨(original hm hh).1,remaining hm hh ?_⟩
  intro a c r K U D path _ _ _ wide
  have := widths path
  omega

theorem next_clock {m h a c r K U D : ℕ} (p : Pre m (A m h) a c r K U D)
    (stop : a=min c r+1) (diff : min c r+3 ≤ max c r)
    (early : 1+K+U ≤ 10+3*h) :
    1+K+U=10+3*h ∧ K=7+3*h ∧ U=2 ∧ D=0 ∧ a=m ∧ min c r+1=m ∧ max c r=m+2 ∧
    a+c+r+D=3*m+1 := by
  have w := widths p
  have v := inventory p
  unfold A at v
  omega

#print axioms square_clock
#print axioms gapTwo
#print axioms remaining
#print axioms original_through_15
#print axioms next_clock
end OMA.S_oeis_a225551.SquareCrossing
