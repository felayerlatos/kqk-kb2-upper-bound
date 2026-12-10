import Narrow
import CapChecks
import WestChecks
namespace OMA.S_oeis_a225551.NarrowHandoff
open TimedHandoff StraightTurn KnightRun
open EdgeBridge (offset tr up)
private theorem play {n k N : ℕ} {x y : ℤ} {w q Q : Pt} {cost : AlignedHandoff.Limits}
    {kids : List ℕ} {rows : ℕ → AlignedHandoff.Turn}
    (fit : AlignedHandoff.FitsCut n k x y cost) (pos : 1 ≤ k)
    (space : 5 ≤ x ∧ x+5 < n ∧ 5 ≤ y ∧ y+5 < n)
    (wm : whiteFree w q (0,0) w Q=true)
    (arcs : AlignedHandoff.arcs rows N w Q cost kids=true)
    (cert : ∀ j < N, AlignedHandoff.turnOK rows N j=true) :
    Win n k (offset x y w) (offset x y q) (x,y) := by
  have W := whiteFree_ok space wm
  have A := AlignedHandoff.pay_replies rows fit (by omega) arcs
    (by intro j hj X Y f;exact AlignedHandoff.turn_sound rows N cert (k-1) j hj X Y f)
  have z : offset x y (0,0)=(x,y) := by simp [offset,tr,up]
  cases k with
  | zero => omega
  | succ k => exact ⟨_,_,by simpa only [z] using W,by simpa only [z] using A.1,by simpa only [z,Nat.succ_sub_one] using A.2⟩

theorem toward_top {n c r s : ℕ} (width : n=c+s) (height : c ≤ r ∧ r ≤ c+1)
    (floor : 19 ≤ n-r) (horiz : s+4 ≤ r) :
    Win n (3*(n-r)+5) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ∧ 3*(n-r)+5 ≤ 2*c+r-2 := by
  let x : ℤ := (n:ℤ)-c+1
  let y : ℤ := (n:ℤ)-r
  have fit : AlignedHandoff.FitsCut n (3*(n-r)+5) x y Cap.entryLimits := by
    simp only [AlignedHandoff.FitsCut,Cap.entryLimits,x,y];omega
  have space : 5 ≤ x ∧ x+5 < n ∧ 5 ≤ y ∧ y+5 < n := by dsimp [x,y];omega
  have H := play (w:=(0,-2)) (q:=(-2,-1)) fit (by omega) space (by decide) Cap.initial_arcs Cap.turns_checked
  refine ⟨?_,by omega⟩
  convert swapWin (rotateWin H) using 1 <;> simp [rot,offset,tr,up,x,y,Prod.ext_iff] <;> omega

theorem toward_left {n c r s : ℕ} (width : n=c+s) (height : c ≤ r ∧ r ≤ c+1)
    (floor : 23 ≤ c) (horiz : r ≤ s+3) :
    Win n (3*c-6) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ∧ 3*c-6 ≤ 2*c+r-2 := by
  let x : ℤ := (r:ℤ)-1
  let y : ℤ := (c:ℤ)-2
  have fit : AlignedHandoff.FitsCut n (3*c-6) x y West.entryLimits := by
    simp only [AlignedHandoff.FitsCut,West.entryLimits,x,y];omega
  have space : 5 ≤ x ∧ x+5 < n ∧ 5 ≤ y ∧ y+5 < n := by dsimp [x,y];omega
  have H := play (w:=(2,0)) (q:=(1,2)) fit (by omega) space (by decide) West.initial_arcs West.turns_checked
  refine ⟨?_,by omega⟩
  convert swapWin H using 1 <;> simp [offset,tr,up,x,y,Prod.ext_iff] <;> omega

theorem joined {n c r s : ℕ} (width : n=c+s) (height : c ≤ r ∧ r ≤ c+1)
    (region : (33 ≤ r ∧ 17 ≤ s) ∨ (23 ≤ c ∧ 20 ≤ s)) :
    Win n (2*c+r-2) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  by_cases side : r ≤ s+3
  · obtain ⟨win,paid⟩ := toward_left width height (by omega) side
    exact liftBudget win paid
  by_cases floor : 19 ≤ n-r
  · obtain ⟨win,paid⟩ := toward_top width height floor (by omega)
    exact liftBudget win paid
  obtain ⟨win,paid⟩ := narrow_paid width height (by omega) (by omega)
  exact liftBudget win paid
#print axioms joined
end OMA.S_oeis_a225551.NarrowHandoff
