import Snap
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun StraightTurn Upstream Delayed KeeperDescent
open EdgeBridge (offset tr up)
set_option maxHeartbeats 1500000
theorem gapThree {n c r : ℕ} (size : 15 ≤ min c r) (gap : c+3=r ∨ r+3=c)
    (board : 2*(min c r+1)+9 ≤ n) :
    let a:=min c r+1
    Win n (a+c+r) (pair a a) (pair c r) (turnB c r) := by
  dsimp only
  rcases gap with eq|eq
  · have H := @root0 (c+1) n (by omega) (by omega)
    convert H using 1 <;> simp [shift,offset,tr,up,pair,turnB,Prod.ext_iff] <;> omega
  · have H := @root1 (r+1) n (by omega) (by omega)
    convert H using 1 <;> simp [shift,offset,tr,up,pair,turnB,Prod.ext_iff] <;> omega

theorem wideStart {n s L D : ℕ} (wide : s+40 ≤ L) (west : L+19 ≤ 2*s) (board : 2*L+5 ≤ n)
    (x y : ℤ) (shape : (x=(s:ℤ)-2 ∧ y=(L:ℤ)-1) ∨ (x=(s:ℤ)-1 ∧ y=(L:ℤ)-2)) :
    Win n (2*s+L+1+D) (pair (s+1) (s+1)) (pair s L) (x,y) := by
  apply chase (D:=(D:ℤ)) (s:=(s:ℤ)) (L:=(L:ℤ)) (by omega) (by omega) (by omega) (by omega)
    (fun k i j x y => snap k i j x y) _ 0
  all_goals first | (unfold Cell;omega) | omega

theorem skew {n c r D : ℕ} (wide : min c r+40 ≤ max c r) (west : max c r+19 ≤ 2*min c r)
    (board : 2*max c r+5 ≤ n) :
    let a:=min c r+1
    Win n (a+c+r+D) (pair a a) (pair c r) (turnB c r) := by
  dsimp only
  by_cases e : c ≤ r
  · have H := @wideStart n c r D (by omega) (by omega) (by omega) ((c:ℤ)-2) ((r:ℤ)-1) (Or.inl ⟨rfl,rfl⟩)
    convert H using 1 <;> simp [pair,turnB,Prod.ext_iff] <;> omega
  · have H := @wideStart n r c D (by omega) (by omega) (by omega) ((r:ℤ)-1) ((c:ℤ)-2) (Or.inr ⟨rfl,rfl⟩)
    convert swapWin H using 1 <;> simp [pair,turnB,Prod.ext_iff] <;> omega

/-- A conditional proof for the specified original Start with a strictly smaller frontier. -/
theorem remaining {m h : ℕ} (hm : 1 ≤ m) (hh : h ≤ m)
    (finish : ∀ a c r K U D : ℕ, Pre m (A m h) a c r K U D →
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (1+K+U) (pair a a) (pair c r) (turnB c r) →
      a=min c r+1 → D+10 < min c r → 18 ≤ max c r → min c r+4 ≤ max c r →
      (max c r < min c r+40 ∨ 2*min c r < max c r+19) →
      (1+K+U)+(a+c+r+D)=target (dim m h) →
      Win (dim m h) (a+c+r+D) (pair a a) (pair c r) (turnB c r)) :
    Win (dim m h) (target (dim m h)) (pair (A m h+1) (A m h+1))
      (pair (m+1) (m+2)) (pair m m) := by
  apply SquareCrossing.remaining hm hh
  intro a c r K U D path seen stop cost lg gap acc
  have wi := widths path
  by_cases three : min c r+3=max c r
  · have H := @gapThree (dim m h) c r (by omega) (by omega) (by unfold dim;omega)
    dsimp only at H;rw [← stop] at H
    exact liftBudget H (by omega)
  by_cases paid : min c r+40 ≤ max c r ∧ max c r+19 ≤ 2*min c r
  · have H := @skew (dim m h) c r D paid.1 paid.2 (by unfold dim;omega)
    dsimp only at H;rw [← stop] at H;exact H
  exact finish a c r K U D path seen stop cost lg (by omega) (by omega) acc

theorem earliestFour {m h a c r K U D : ℕ} (p : Pre m (A m h) a c r K U D)
    (stop : a=min c r+1) (diff : min c r+4 ≤ max c r)
    (early : 1+K+U ≤ 12+3*h) :
    1+K+U=12+3*h ∧ K=8+3*h ∧ U=3 ∧ D=0 ∧ a=m-1 ∧ min c r+2=m ∧ max c r=m+2 ∧
    a+c+r+D=3*m-1 := by
  have w:=widths p
  have z:=inventory p
  unfold A at z
  omega
#print axioms remaining
#print axioms gapThree
#print axioms skew
#print axioms earliestFour
end OMA.S_oeis_a225551.SkewPursuit