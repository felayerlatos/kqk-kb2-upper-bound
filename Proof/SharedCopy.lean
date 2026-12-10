import SharedRail
import SharedSmall
namespace OMA.S_oeis_a225551.Shared
open KnightRun
open EdgeBridge (After)
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false

def Step (c r x y : ℤ) := (x=c-2 ∧ y=r-1) ∨ ((x=c-1 ∨ x=c-2) ∧ y=r-3)

/-- WK lies in the moving rectangle. Its actual control must be kept at the near corner. -/
theorem shape {n : ℕ} {a c r f g : ℤ} (king : a=0 ∨ a=1)
    (walls : 2 ≤ c ∧ 3 ≤ r) :
    BMove n (a,a) (c,r) (c-1,r-2) (f,g) ↔
    OnBoard n (f,g) ∧ (a+2 ≤ f ∨ a+2 ≤ g) ∧ Step c r f g := by
  constructor
  · rintro ⟨on,adj,ne,far,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj far
    simp [Prod.ext_iff] at ne
    have board:=on;unfold OnBoard at board;dsimp at board
    have dist : a+2 ≤ f ∨ a+2 ≤ g := by omega
    have nq : (f,g)≠(c,r) := by simp [Prod.ext_iff];omega
    have line : ¬ DefenseLine (c,r) (f,g) := fun h =>
      (safe.resolve_left nq) (centre_attack_leftBelow h nq (by dsimp;omega))
    simp [DefenseLine] at line
    exact ⟨on,dist,by unfold Step;omega⟩
  · rintro ⟨on,dist,step⟩
    unfold Step at step
    exact ⟨on,by simp [KAdj,abs_le,Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
      by simp [KAdj,abs_le,Prod.ext_iff];omega,Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem edgeTail {n : ℕ} {a h u b : ℤ} (big : 9<n) (king : a=0 ∨ a=1)
    (pos : a+2 ≤ b ∧ ((h=3 ∧ u+2<n) ∨ (h=2 ∧ u+1<n)) ∧ 2 ≤ u)
    (how : (h=3 ∧ (b=u-1 ∨ b=u-2)) ∨ (h=2 ∧ (u=b+1 ∨ u=b+3) ∧ a+4 ≤ u)) :
    Win n (if h=3 then (u+1-a).toNat else (u-a).toNat) (a,a) (u,h) (b,0) := by
  let z:=if h=3 then u else b
  by_cases large : 7 ≤ z
  · have close : z-2 ≤ b ∧ b ≤ z := by dsimp [z];split <;> omega
    have inside : z+2<n := by dsimp [z];split <;> omega
    have delta : (z+2-u=2 ∧ h=3) ∨ ((z+2-u=1 ∨ z+2-u= -1) ∧ h=2) := by dsimp [z];split <;> omega
    have mv : WMove n (a,a) (u,h) (b,0) (a,a) (z+2,1) := by
      right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp,?_⟩
      rcases delta with e|⟨v,hh⟩
      · exact ⟨(1,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;simp [Prod.ext_iff];omega⟩
      · rcases v with v|v
        · exact ⟨(1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
        · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
    rcases king with rfl|rfl
    · exact liftBudget (edgeFromCorner large inside close mv) (by dsimp [z] at *;split <;> omega)
    · exact liftBudget (edgeKingOne large inside close mv) (by dsimp [z] at *;split <;> omega)
  · apply shortEnd king big (by dsimp [z] at large;split at large <;> omega)
    dsimp [z] at large;split at large <;> omega

/-- Any mixture of outward/turn replies. Cost is post-white and excludes the mounting white move. -/
theorem cornerCopy {n : ℕ} (big : 9<n) {a : ℤ} (king : a=0 ∨ a=1)
    (k : ℕ) (c r : ℤ) (walls : 2 ≤ c ∧ 3 ≤ r ∧ c+r ≤ n)
    (safe : a+2 ≤ c-1 ∨ a+2 ≤ r-2) (fund : 2*c+r-4-a ≤ k) :
    After n k (a,a) (c,r) (c-1,r-2) := by
  induction k generalizing c r with
  | zero => omega
  | succ k ih =>
    have spec := fun x y => @shape n a c r x y king (by omega)
    have alive : ∃ z,BMove n (a,a) (c,r) (c-1,r-2) z := by
      by_cases fwd : a+2 ≤ c-1 ∨ a+2 ≤ r-3
      · exact ⟨(c-1,r-3),(spec _ _).2 ⟨by simp [OnBoard];omega,fwd,by unfold Step;omega⟩⟩
      · exact ⟨(c-2,r-1),(spec _ _).2 ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩⟩
    refine ⟨Or.inr alive,?_⟩
    rintro ⟨f,g⟩ bm
    obtain ⟨on,far,step⟩ := (spec _ _).1 bm
    have opt:=step;unfold Step at opt
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    have on' := on;unfold OnBoard at on';dsimp at on'
    by_cases south : g=0
    · subst g
      exact liftBudget (edgeTail (n:=n) (a:=a) (h:=r) (u:=c) (b:=f) big king (by omega) (by omega))
        (by split <;> omega)
    by_cases west : f=0
    · subst f
      have p:=edgeTail (n:=n) (a:=a) (h:=c) (u:=r) (b:=g) big king (by omega) (by omega)
      exact liftBudget (swapWin p) (by split <;> omega)
    have mv : WMove n (a,a) (c,r) (f,g) (a,a) (f+1,g+2) := by
      right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp,?_⟩
      rcases opt with ⟨rfl,rfl⟩|⟨eq,rfl⟩
      · exact ⟨(-1,1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
      · rcases eq with rfl|rfl
        · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
        · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
    refine ⟨_,_,mv,?_⟩
    have p := ih (f+1) (g+2) (by omega) (by omega) (by omega)
    change After n k (a,a) (f+1,g+2) (f,g)
    simpa only [add_sub_cancel_right] using p

#print axioms cornerCopy
end OMA.S_oeis_a225551.Shared