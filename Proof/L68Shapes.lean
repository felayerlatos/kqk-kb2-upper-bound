import L61Pane

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower41 SolLower42 SolLower45 SolLower57 SolLower61

def pane68 (p : P45) : Prop := -3≤p.1 ∧ p.1≤3 ∧ -3≤p.2 ∧ p.2≤3

def box68 (s : Side42) (d : ℤ) (p : P45) : Prop :=
  match s with
  | .west => -d≤p.1 ∧ p.1≤1 ∧ -1≤p.2 ∧ p.2≤1
  | .east => -1≤p.1 ∧ p.1≤d ∧ -1≤p.2 ∧ p.2≤1
  | .south => -1≤p.1 ∧ p.1≤1 ∧ -d≤p.2 ∧ p.2≤1
  | .north => -1≤p.1 ∧ p.1≤1 ∧ -1≤p.2 ∧ p.2≤d

instance (s : Side42) (d : ℤ) (p : P45) : Decidable (box68 s d p) := by
  cases s <;> unfold box68 <;> infer_instance

theorem boxPane68 {s : Side42} {d : ℤ} {p : P45} (h : box68 s d p) (cap : d≤3) :
    pane68 p := by
  cases s <;> simp [box68,pane68] at * <;> omega

structure Seat68 where
  dir : Side42
  lead : P45
  cells : List P45

instance : Inhabited Seat68 := ⟨⟨.west,(0,0),[]⟩⟩

structure Pair68 where
  a : Seat68
  b : Seat68
deriving Inhabited

def seatOk68 (q : P45) (d : ℤ) (v : Seat68) : Bool :=
  decide (KAdj (0,0) v.lead) && (v.cells.contains v.lead &&
  v.cells.all (fun z =>
    decide (box68 v.dir d z ∧ ¬DefenseLine q z) &&
    v.cells.any (fun a => v.cells.any (fun c =>
      decide (KAdj z a ∧ KAdj z c ∧ spans57 z a c)))))

def pairOk68 (q : P45) (d : ℤ) (v : Pair68) : Bool :=
  decide (v.a.dir≠v.b.dir) && (seatOk68 q d v.a && seatOk68 q d v.b)

def SeatGood68 (q : P45) (d : ℤ) (v : Seat68) : Prop :=
  KAdj (0,0) v.lead ∧ v.lead∈v.cells ∧
    (∀ z ∈ v.cells, box68 v.dir d z) ∧ Static61 q v.cells

theorem seatSound68 {q : P45} {d : ℤ} {v : Seat68} (h : seatOk68 q d v=true) :
    SeatGood68 q d v := by
  obtain ⟨adj,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hm,hc⟩ := Bool.and_eq_true_iff.mp hs
  have each (z : P45) (hz : z∈v.cells) :=
    Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hc) z hz)
  refine ⟨of_decide_eq_true adj,List.contains_iff_mem.mp hm,
    fun z hz => (of_decide_eq_true (each z hz).1).1,
    fun z hz => (of_decide_eq_true (each z hz).1).2,?_⟩
  intro z hz
  obtain ⟨a,ha,aa⟩ := List.any_eq_true.mp (each z hz).2
  obtain ⟨c,hc,cc⟩ := List.any_eq_true.mp aa
  exact ⟨a,ha,c,hc,of_decide_eq_true cc⟩

theorem pairSound68 {q : P45} {d : ℤ} {v : Pair68} (h : pairOk68 q d v=true) :
    v.a.dir≠v.b.dir ∧ SeatGood68 q d v.a ∧ SeatGood68 q d v.b := by
  obtain ⟨ne,ab⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨of_decide_eq_true ne,seatSound68 a,seatSound68 b⟩

def farVec68 (p : P45) : Prop := p.1≤-2 ∨ 2≤p.1 ∨ p.2≤-2 ∨ 2≤p.2

def axisH68 (q : P45) : Prop := q.2=0 ∧ (q.1=2 ∨ q.1=-2)
def axisV68 (q : P45) : Prop := q.1=0 ∧ (q.2=2 ∨ q.2=-2)
def reg68 (q : P45) : Prop := farVec68 q ∧ ¬axisH68 q ∧ ¬axisV68 q

instance (p : P45) : Decidable (reg68 p) := by
  unfold reg68 farVec68 axisH68 axisV68
  infer_instance

end OMA.S_oeis_a225551.SolLower68