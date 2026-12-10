import L73Invariant

namespace OMA.S_oeis_a225551.SolLower73
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
open private pos41 from L41Rebate
open private boardFrom45 from L45Rect
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geo73" : tactic =>
  `(tactic| (simp [at73,O73,loc72,pt71,uf71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,sideDist42,dec68,white73,queen73] at * <;> omega))

/-- Unlike the specialised floors wrapper, the static alternating
local game can retain an arbitrary predicate on its whole set. -/
theorem keepSeatProperty73 {n k : ℕ} {P : P45 → Prop} {q w b : P45} {R : List P45}
    (shape : Static61 q R) (on : ∀ p∈R, OnBoard n p)
    (fit : ∀ p∈R, P p) (mem : b∈R) : Keep45 n P q k w b := by
  induction k generalizing w b with
  | zero => exact fit b mem
  | succ k ih =>
    refine ⟨fit b mem,?_⟩
    intro U _ _ gap
    have sep := pos41 (show Apart U b from gap)
    obtain ⟨f,rep,_,hf⟩ := staticStep61 mem shape on (kingFar61 sep.1 sep.2)
    exact ⟨f,rep,Or.inr (ih hf)⟩

abbrev eastF73 (l : ℕ) := dec68 (baseF73 l) (some .east)
def mobileDebt73 (n : ℕ) (F : R45) (b : P45) : Prop := ∃ a, OneDebt70 n F a b

theorem eastShelfDebt73 {l : ℕ} (_big : 9≤l) {b : P45} (mem : b∈eastShelf73) :
    mobileDebt73 (2*l+1) (eastF73 l) (at73 l b) := by
  have exactDebt (p : P45) (u : p∈eastShelf73) :
      OneDebt70 (2*l+1) (eastF73 l) (if p.2=1 then .north else .east) (at73 l p) := by
    simp [eastShelf73] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      constructor
      · intro s
        cases s <;> geo73
      · intro s ne
        cases s <;> (first | contradiction | geo73)
  exact ⟨_,exactDebt b mem⟩

/-- After making a truly necessary East debit, the six-seat
reserve does not protect a fixed face. It protects BOTH floors
and a movable one-layer debt: all positions lack extra stock
on at most one face. No length of the intervening King segment
is assumed, and the East bill is not reset. -/
theorem rotateAfterEast73 {l k : ℕ} (big : 9≤l) {w : P45} :
    Keep45 (2*l+1) (mobileDebt73 (2*l+1) (eastF73 l)) (at73 l queen73) k w (at73 l (1,-1)) := by
  have geom := reserveCertified69 (by decide : reserveCheck69 queen73 eastShelf73=true)
  have shape : Static61 (at73 l queen73) (eastShelf73.map (at73 l)) := by
    apply staticShift61
    rw [subAdd61]
    exact geom
  have fit (f : P45) (hf : f∈eastShelf73.map (at73 l)) :
      mobileDebt73 (2*l+1) (eastF73 l) f := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
    exact eastShelfDebt73 big hz
  have nn (s : Side42) : 0≤eastF73 l s := by cases s <;> geo73
  refine keepSeatProperty73 shape (fun f hf => ?_) fit (List.mem_map.mpr ⟨(1,-1),by decide,rfl⟩)
  obtain ⟨_,hd⟩ := fit f hf
  exact boardFrom45 nn hd.1

theorem chooseEastDebt73 {l k : ℕ} (big : 9≤l) :
    ∃ f,
      BMove (2*l+1) (at73 l white73) (at73 l queen73) (at73 l (0,0)) f ∧ f≠at73 l queen73 ∧
      Bill68 (baseF73 l) (eastF73 l) (bump68 (fun _ => 0) .east) 1 0 ∧
      Keep45 (2*l+1) (mobileDebt73 (2*l+1) (eastF73 l)) (at73 l queen73) k (at73 l white73) f := by
  have rep := allowedLocal69 (by decide : replies69 white73 queen73 (0,0) [(0,1),(1,-1),(1,1)]=true)
    (by decide : ((1,-1):P45)∈[(0,1),(1,-1),(1,1)]) (by geo73 : OnBoard (2*l+1) (at73 l (1,-1)))
  have base : Bill68 (baseF73 l) (baseF73 l) (fun _ => 0) 0 0 := by simp [Bill68,total68]
  have bill := billBump68 base (by decide : Side42.east≠.north) (show (0:ℤ)≤0 from le_rfl)
  exact ⟨_,rep.1,rep.2,bill,rotateAfterEast73 big⟩

theorem nextFarPlain73 {l k : ℕ} (big : 9≤l) {w Q b : P45}
    (held : mobileDebt73 (2*l+1) (eastF73 l) b)
    (far : farK68 w b) (nq : Q≠b) :
    Mount68 (2*l+1) k (dec68 (eastF73 l) none) w Q b := by
  obtain ⟨_,debt⟩ := held
  have width : width45 (2*l+1) (eastF73 l) := by
    simp [width45,dec68,uf71]
    omega
  exact oneDebtFar73 far (by intro s; cases s <;> geo73) width debt nq

#print axioms keepSeatProperty73
#print axioms eastShelfDebt73
#print axioms rotateAfterEast73
#print axioms chooseEastDebt73
#print axioms nextFarPlain73
end OMA.S_oeis_a225551.SolLower73