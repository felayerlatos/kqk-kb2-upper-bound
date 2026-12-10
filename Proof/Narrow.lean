import PivotChecks
import Mirror
import Aligned
namespace OMA.S_oeis_a225551.NarrowHandoff
open StraightTurn KnightRun TimedHandoff
open EdgeBridge (offset tr up)
private theorem fixed_turn {n k : ℕ} {x y : ℤ} (fit : AlignedHandoff.FitsCut n k x y entryLimits) :
    Win n k (offset x y (-2,0)) (offset x y (-1,-2)) (x,y) := by
  have space : 5 ≤ x ∧ x+5 < n ∧ 5 ≤ y ∧ y+5 < n := by
    simp only [AlignedHandoff.FitsCut,entryLimits] at fit;omega
  have pos : 1 ≤ k := by simp only [AlignedHandoff.FitsCut,entryLimits] at fit;omega
  have W := @whiteFree_ok x y (-2,0) (-1,-2) (0,0) (-2,0) (-1,-3) n space (by decide)
  have A := AlignedHandoff.pay_replies turn fit (by omega) initial_arcs
    (by intro j hj X Y f;exact AlignedHandoff.turn_sound turn nTurn turns_checked (k-1) j hj X Y f)
  have z : offset x y (0,0)=(x,y) := by simp [offset,tr,up]
  cases k with
  | zero => omega
  | succ k => exact ⟨_,_,by simpa only [z] using W,by simpa only [z] using A.1,by simpa only [z,Nat.succ_sub_one] using A.2⟩

/-- The anti-diagonal isometry sends the physical right edge to rank zero.
One queen move begins both the corner policy and the parametric descent. -/
theorem narrow_paid {n c r s : ℕ} (width : n=c+s) (height : c ≤ r ∧ r ≤ c+1)
    (low : 17 ≤ s) (high : s+14 ≤ r) :
    Win n (3*s+12) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ∧ 3*s+12 ≤ 2*c+r-2 := by
  let x : ℤ := (n:ℤ)-r
  let y : ℤ := (n:ℤ)-c+1
  have fit : AlignedHandoff.FitsCut n (3*s+12) x y entryLimits := by
    simp only [AlignedHandoff.FitsCut,entryLimits,x,y];omega
  refine ⟨?_,by omega⟩
  convert rotateWin (fixed_turn fit) using 1 <;> simp [rot,offset,tr,up,x,y,Prod.ext_iff] <;> omega

#print axioms narrow_paid
end OMA.S_oeis_a225551.NarrowHandoff
