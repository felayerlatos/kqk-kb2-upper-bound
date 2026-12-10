module
public import SolRoof
public import SolWest
@[expose] public section
namespace OMA.S_oeis_a225551.SolHandoff
open KnightRun Shared EvenWindow DeepArrival
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
theorem floorTail {n : ℕ} {u x y : ℤ} (big : 17<n)
    (room : 13≤u ∧ u≤(n:ℤ)-2)
    (from_ : u-5≤x) (cell : Strip u x y) :
    Win n (u-4).toNat (6,2) (u,5) (x,y) := by
  let a : ℤ := (n:ℤ)-2-u
  let h : ℤ := u-5
  let f : ℤ := u+1-x
  have desc : Band 5 f y := by unfold Strip at cell;unfold Band;dsimp [f];omega
  have p : Win n (h+1).toNat (a+h,2) (a+1,5) (a+f,y) := by
    by_cases edge : a=0
    · exact SouthD4.trackEdge (n:=n) (by omega) a 5 (Or.inr rfl) (h-8).toNat h f y
        (by unfold Strip at cell;dsimp [a,h,f] at *;omega) desc
    · exact WestClock.track (n:=n) (by omega) a 5 (Or.inr rfl) (h-8).toNat h f y
        (by unfold Strip at cell;dsimp [a,h,f] at *;omega) desc
  have w := FileMirror.rotateWin p
  simp only [FileMirror.rot] at w
  convert w using 1 <;> (try simp [Prod.ext_iff]) <;> dsimp [a,h,f] <;> omega


theorem paidChase {n : ℕ} (big : 17<n) : FinalChase n :=
  fun room x cell => floorTail big room x cell

#print axioms paidChase
end OMA.S_oeis_a225551.SolHandoff
