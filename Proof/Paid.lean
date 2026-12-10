import PolicyChecks
import TimedCut
import Types
namespace OMA.S_oeis_a225551.AlignedHandoff
open TimedHandoff StraightTurn KnightRun
open EdgeBridge (offset tr up)
def reset (c : ℕ) (x : ℤ) : ℤ := if (c:ℤ)-x=2 then 3 else 2
def slot (l : ℤ) (d : ℕ) (m : ℤ) : ℕ :=
  let j := (l+1).toNat
  let e := if m=3 then 1 else 0
  if d=1 then 2*j+e else if d=2 then 6+j else if d=3 then 9+2*j+e else 15+2*j+e
theorem all_near_types {l m : ℤ} {d : ℕ} (lag : -1 ≤ l ∧ l ≤ 1) (depth : 1 ≤ d ∧ d ≤ 4)
    (offsets : m=2 ∨ m=3) (cell : d=2 → m=2) :
    let j := slot l d m
    j < nKinds ∧ (kind j).lag=l ∧ (kind j).d=d ∧ (kind j).m=m := by
  obtain ⟨ll,lu⟩ := lag
  obtain ⟨dl,du⟩ := depth
  rcases offsets with rfl|rfl <;> interval_cases l <;> interval_cases d <;> first | decide | omega

def Paid (n c r t : ℕ) (i x y : ℤ) : Prop := ∃ j < nKinds,
  let g := kind j
  i=x+g.lag ∧ (r:ℤ)=y+g.d ∧ g.m=reset c x ∧ 4+g.level ≤ y ∧
    14+3*(y-4)+g.u ≤ (2*c+r-t:ℕ) ∧ Span n x y g.west g.east g.north
theorem paid_win {n c r t : ℕ} {i x y : ℤ} (room : c+4 < n) (rank : r < n)
    (p : Cell c r x y) (h : Paid n c r t i x y) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨j,hj,wi,rh,move,low,time,sides⟩ := h
  let g := kind j
  let k := 2*c+r-t-14
  have take := after_gate row count board_cert g (gate_cert j hj) k x y low
    (by dsimp [k,g] at *;omega) sides
  have w : offset x y (king g)=(i,(r:ℤ)+1) := by simp [offset,tr,up,king,g,Prod.ext_iff];omega
  have q : offset x y (queen g)=(x+g.m,(r:ℤ)) := by simp [offset,tr,up,queen,g,Prod.ext_iff];omega
  have b : offset x y (0,0)=(x,y) := by simp [offset,tr,up]
  rw [w,q,b] at take
  have opt : g.m=2 ∨ g.m=3 := by dsimp [g];rw [move];unfold reset;split_ifs <;> omega
  have diff : (c:ℤ)≠x+g.m := by dsimp [g];rw [move];unfold reset;split_ifs <;> omega
  exact liftBudget (plant (by omega) p diff opt take (by omega)) (by dsimp [k,g] at *;omega)

theorem aligned_gate {n c r t : ℕ} {x : ℤ} (room : c+4 < n) (rank : r < n)
    (file : (c:ℤ)-x=2) (depth : 6 ≤ r) (p : Cell c r x ((r:ℤ)-1))
    (space : (r:ℤ)+6 ≤ x ∧ x+r+6 < n ∧ (r:ℤ)+9 < n)
    (budget : 3*r ≤ 2*c+r-t) :
    Win n (2*c+r-t) (x,(r:ℤ)+1) (c,r) (x,(r:ℤ)-1) := by
  apply paid_win room rank p
  refine ⟨3,by decide,?_⟩
  have tag : (kind 3).lag=0 ∧ (kind 3).d=1 ∧ (kind 3).m=3 ∧ (kind 3).level=1 ∧
      (kind 3).u=1 ∧ (kind 3).west=1 ∧ (kind 3).east=1 ∧ (kind 3).north=0 := by decide
  obtain ⟨a,b,z,e,f,g,h,k⟩ := tag
  have money : 3*(r:ℤ) ≤ (↑(2*c+r-t):ℤ) := by exact_mod_cast budget
  simp only [a,b,z,e,f,g,h,k,reset,file,if_true,Span,Nat.cast_one,Nat.cast_zero]
  obtain ⟨west,east,north⟩ := space
  exact ⟨by omega,by omega,True.intro,by omega,by linarith only [money],by linarith only [west],
    by linarith only [east],by linarith only [north]⟩

/-- Only genuine first arrivals outside the side, earlier six-gate, and newly paid entries. -/
theorem straight_classified {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → 2 ≤ x → ¬SixEntry n c r i x y →
      Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      ¬Paid n c r t i x y → Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply reachable_timed (by omega) hr height room
  intro t i x y clock early wi on lag p rel late
  by_cases edge : x ≤ 1
  · exact liftBudget (side_handoff (by omega) hr room top wi lag p edge) (by omega)
  by_cases six : SixEntry n c r i x y
  · apply liftBudget (deep_six_win room p six);unfold SixEntry at six;unfold Cell at p;omega
  by_cases newgate : Paid n c r t i x y
  · exact paid_win room (by omega) p newgate
  exact finish t i x y clock early wi on lag p (by omega) six rel late newgate
#print axioms straight_classified
end OMA.S_oeis_a225551.AlignedHandoff
