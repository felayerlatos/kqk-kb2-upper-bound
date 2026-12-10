import Board
import Side
import Timed
namespace OMA.S_oeis_a225551.TimedHandoff
open StraightTurn KnightRun
open EdgeBridge (After raw offset tr up raw_ok)
def gates := raw (1,3) (2,2) (0,0)
def gatesOK : Bool := gates.all fun z => decide (z≠(2,2)) && entrances.any fun i =>
  let s := sig i
  decide (i < Nsig ∧ (1,3)=recenter z s.w ∧ (2,2)=recenter z s.q ∧ 3*z.2+s.u ≤ 5)
theorem six_gates : gates=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
theorem gates_checked : gatesOK=true := by decide
abbrev FloorChecks := (List.range Nleaf).all (leafOK leaf Nleaf)=true ∧
  (List.range Nsig).all linkOK=true

theorem six_after (checks : FloorChecks) {n r : ℕ} (x : ℤ) (depth : 7 ≤ r)
    (room : 3*(r:ℤ)+3 ≤ x ∧ x+(3*r+3:ℤ) < n ∧ ((r:ℤ)-2)+(3*r+3:ℤ) < n) :
    After n (3*r) (x+1,(r:ℤ)+1) (x+2,r) (x,(r:ℤ)-2) := by
  let h : ℤ := (r:ℤ)-2
  have wk : offset x h (1,3)=(x+1,(r:ℤ)+1) := by simp [offset,tr,up,h];omega
  have qu : offset x h (2,2)=(x+2,(r:ℤ)) := by simp [offset,tr,up,h]
  have bk : offset x h (0,0)=(x,(r:ℤ)-2) := by simp [offset,tr,up,h]
  rw [← wk,← qu,← bk]
  have first : (-1,0) ∈ raw (1,3) (2,2) (0,0) := by decide
  refine ⟨Or.inr ⟨offset x h (-1,0),raw_ok.2 ⟨by simp [offset,tr,up,h,OnBoard];omega,first⟩⟩,?_⟩
  intro dest move
  let z : Pt := (dest.1-x,dest.2-h)
  have ez : dest=offset x h z := by simp [offset,tr,up,z]
  rw [ez] at move
  have hz := (raw_ok.1 move).2
  have go := gates_checked
  simp only [gatesOK,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at go
  obtain ⟨nonq,i,_,hi,hw,hq,cost⟩ := go z hz
  have st := EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1
  simp [EdgeBridge.near,abs_le] at st
  have translate (p : Pt) : offset x h (recenter z p)=offset (x+z.1) (h+z.2) p := by
    simp [offset,tr,up,recenter,add_assoc]
  have done := floor_of_checks checks.1 checks.2 (n:=n) (3*r-13) i hi (x+z.1) (h+z.2)
    (by dsimp [h];omega) (by dsimp [h];omega) (by unfold Margins;dsimp [h];omega)
  refine ⟨by rw [ez];simpa [offset] using nonq,?_⟩
  rw [hw,hq,translate,translate,ez]
  exact liftBudget done (by omega)

theorem inner_handoff (checks : FloorChecks) {n c r : ℕ} (x : ℤ) (depth : 7 ≤ r)
    (cell : Cell c r x ((r:ℤ)-2)) (shift : (c:ℤ)≠x+2) (oldRoom : c+4 < n)
    (room : 3*(r:ℤ)+3 ≤ x ∧ x+(3*r+3:ℤ) < n ∧ ((r:ℤ)-2)+(3*r+3:ℤ) < n) :
    Win n (3*r+1) (x+1,(r:ℤ)+1) (c,r) (x,(r:ℤ)-2) :=
  plant (by omega) cell shift (Or.inl rfl) (six_after checks x depth room) (by omega)

theorem unbounded_entry (checks : FloorChecks) (r : ℕ) (depth : 10 ≤ r) :
    let c := 5*r+1
    let n := 12*r+30
    let x := (c:ℤ)-3
    let t := c+2-r
    Win n (2*c+r-t) (x+1,(r:ℤ)+1) (c,r) (x,(r:ℤ)-2) := by
  dsimp only
  apply liftBudget (inner_handoff checks _ (by omega) (by unfold Cell;push_cast;omega)
    (by push_cast;omega) (by omega) (by push_cast;omega))
  omega

/-- Callback for the remaining cut. All first-two-file cases are discharged;
    the terminal budget and the actual post-vertical width travel together. -/
theorem straight_except_side {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → 2 ≤ x →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply straight_timed (by omega) hr height room
  intro t i x y clock early wi on lag p late
  by_cases edge : x ≤ 1
  · exact liftBudget (side_handoff (by omega) hr room top wi lag p edge) (by omega)
  · exact finish t i x y clock early wi on lag p (by omega) late
#print axioms inner_handoff
#print axioms unbounded_entry
#print axioms straight_except_side
end OMA.S_oeis_a225551.TimedHandoff
