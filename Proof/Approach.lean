import PolicyChecks
namespace OMA.S_oeis_a225551.AlignedHandoff
open TimedHandoff StraightTurn KnightRun
open EdgeBridge (offset tr up near raw raw_ok)
structure Limits where
  clock : ℤ
  west : ℤ
  east : ℤ
  north : ℤ
  left : ℤ
  right : ℤ
  down : ℤ
  top : ℤ
  level : ℕ
  deriving Inhabited
def FitsCut (n k : ℕ) (x y : ℤ) (a : Limits) :=
  a.level ≤ k ∧ 13+3*(y-4)+a.clock ≤ k ∧
  10+(y-4)+a.west ≤ x ∧ x+10+(y-4)+a.east < n ∧ y+10+a.north < n ∧
  a.left ≤ x ∧ x+a.right < n ∧ a.down ≤ y ∧ y+a.top < n
def Covers (a b : Limits) (dx dy : ℤ) : Prop :=
  b.level+1 ≤ a.level ∧ 1+3*dy+b.clock ≤ a.clock ∧
  -dx+dy+b.west ≤ a.west ∧ dx+dy+b.east ≤ a.east ∧ dy+b.north ≤ a.north ∧
  -dx+b.left ≤ a.left ∧ dx+b.right ≤ a.right ∧ -dy+b.down ≤ a.down ∧ dy+b.top ≤ a.top
instance {a b dx dy} : Decidable (Covers a b dx dy) := by unfold Covers;infer_instance
theorem pay_step {a b : Limits} {n k : ℕ} {x y dx dy : ℤ}
    (start : FitsCut n k x y a) (cover : Covers a b dx dy) :
    FitsCut n (k-1) (x+dx) (y+dy) b := by unfold Covers FitsCut at *;omega
structure Turn where
  w : Pt
  q : Pt
  W : Pt
  Q : Pt
  kids : List ℕ
  terminal : Bool
  home : ℕ
  cost : Limits
  deriving Inhabited
def endpoint (s : Turn) : Prop :=
  let e := row s.home
  s.home < count ∧ s.w=e.s.w ∧ s.q=e.s.q ∧ 4+e.level ≤ s.cost.down ∧
    (e.s.u:ℤ) ≤ s.cost.clock ∧ (e.west:ℤ) ≤ s.cost.west ∧
    (e.east:ℤ) ≤ s.cost.east ∧ (e.north:ℤ) ≤ s.cost.north
instance {s} : Decidable (endpoint s) := by unfold endpoint;infer_instance
def usable (s : Turn) : Prop :=
  1 ≤ s.cost.level ∧ 5 ≤ s.cost.left ∧ 5 ≤ s.cost.right ∧ 5 ≤ s.cost.down ∧ 5 ≤ s.cost.top
instance {s} : Decidable (usable s) := by unfold usable;infer_instance
def arcs (lookup : ℕ → Turn) (N : ℕ) (w q : Pt) (cost : Limits) (kids : List ℕ) : Bool :=
  let zs := raw w q (0,0)
  !zs.isEmpty && zs.all fun z => decide (z≠q) && kids.any fun j =>
    let s := lookup j
    decide (j < N ∧ w=recenter z s.w ∧ q=recenter z s.q ∧ Covers cost s.cost z.1 z.2)
def turnOK (lookup : ℕ → Turn) (N i : ℕ) : Bool :=
  let s := lookup i
  if s.terminal then decide (endpoint s)
  else decide (usable s) && whiteFree s.w s.q (0,0) s.W s.Q &&
    arcs lookup N s.W s.Q s.cost s.kids

theorem pay_replies (lookup : ℕ → Turn) {N n k : ℕ} {x y : ℤ} {w q : Pt}
    {cost : Limits} {kids : List ℕ} (ready : FitsCut n k x y cost)
    (space : 1 ≤ x ∧ x+1 < n ∧ 1 ≤ y ∧ y+1 < n) (edges : arcs lookup N w q cost kids=true)
    (next : ∀ j < N, ∀ X Y : ℤ, FitsCut n (k-1) X Y (lookup j).cost →
      Win n (k-1) (offset X Y (lookup j).w) (offset X Y (lookup j).q) (X,Y)) :
    EdgeBridge.After n (k-1) (offset x y w) (offset x y q) (offset x y (0,0)) := by
  simp only [arcs,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at edges
  obtain ⟨live,all⟩ := edges
  refine ⟨?_,?_⟩
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using live : raw w q (0,0) ≠ [])
    have st := EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1
    simp [near,abs_le] at st
    exact Or.inr ⟨offset x y z,raw_ok.2 ⟨by simp [OnBoard,offset,tr,up];omega,hz⟩⟩
  · intro dest move
    let z : Pt := (dest.1-x,dest.2-y)
    have ez : dest=offset x y z := by simp [z,offset,tr,up]
    rw [ez] at move
    obtain ⟨nonq,found⟩ := all z (raw_ok.1 move).2
    rw [List.any_eq_true] at found
    obtain ⟨j,_,ok⟩ := found
    simp only [decide_eq_true_eq] at ok
    obtain ⟨hj,hw,hq,paid⟩ := ok
    have ts (p : Pt) : offset x y (recenter z p)=offset (x+z.1) (y+z.2) p := by simp [offset,tr,up,recenter,add_assoc]
    refine ⟨by rw [ez];simpa [offset] using nonq,?_⟩
    rw [hw,hq,ts,ts,ez]
    exact next j hj _ _ (pay_step ready paid)

theorem turn_sound (lookup : ℕ → Turn) (N : ℕ) (cert : ∀ i < N, turnOK lookup N i=true)
    {n : ℕ} (k i : ℕ) (hi : i < N) (x y : ℤ) (fit : FitsCut n k x y (lookup i).cost) :
    Win n k (offset x y (lookup i).w) (offset x y (lookup i).q) (x,y) := by
  have land (k i : ℕ) (x y : ℤ) (fit : FitsCut n k x y (lookup i).cost) (endpt : endpoint (lookup i)) :
      Win n k (offset x y (lookup i).w) (offset x y (lookup i).q) (x,y) := by
    obtain ⟨idx,hw,hq,low,clock,w,e,u⟩ := endpt
    rw [hw,hq]
    apply liftBudget (directional_win row count board_cert (k-13) _ idx x y
      (by unfold FitsCut at fit;omega) (by unfold FitsCut at fit;omega)
      (by unfold FitsCut at fit;unfold Span;omega))
    unfold FitsCut at fit;omega
  induction k generalizing i x y with
  | zero =>
    have ok := cert i hi
    by_cases t : (lookup i).terminal=true
    · exact land 0 i x y fit (by simpa [turnOK,t] using ok)
    · simp only [turnOK,if_neg t,Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := ok.1.1;unfold usable at h;unfold FitsCut at fit;omega
  | succ k ih =>
    have ok := cert i hi
    by_cases t : (lookup i).terminal=true
    · exact land (k+1) i x y fit (by simpa [turnOK,t] using ok)
    · simp only [turnOK,if_neg t,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨can,white⟩,edges⟩ := ok
      have space : 5 ≤ x ∧ x+5 < n ∧ 5 ≤ y ∧ y+5 < n := by unfold FitsCut at fit;unfold usable at can;omega
      have b : offset x y (0,0)=(x,y) := by simp [offset,tr,up]
      refine ⟨_,_,by simpa only [b] using whiteFree_ok space white,?_⟩
      rw [← b]
      exact pay_replies lookup fit (by omega) edges (by intro j hj X Y f;exact ih j hj X Y f)
#print axioms turn_sound
end OMA.S_oeis_a225551.AlignedHandoff
