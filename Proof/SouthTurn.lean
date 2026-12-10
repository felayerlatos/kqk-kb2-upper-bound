import CenterLink
import SmallFloor
namespace OMA.S_oeis_a225551.SouthTurn
open KnightRun Shared EastSwitch
open EdgeBridge (After)
open private shape live from JointRail
set_option linter.unnecessarySeqFocus false

def Replies (u v : ℤ) (z : Sq) :=
  z=(u-3,v-2) ∨ z=(u-1,v-2) ∨ z=(u-3,v-1)

theorem replies {n : ℕ} {u v : ℤ} (room : 3≤u ∧ u<n ∧ 2≤v ∧ v<n ∧ (7≤u ∨ 6≤v)) (z : Sq) :
    BMove n (2,2) (u,v) (u-2,v-1) z ↔ Replies u v z := by
  rcases z with ⟨f,g⟩
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(u,v) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (u,v) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (by dsimp;omega))
    simp [DefenseLine] at miss
    simp [Replies,Prod.ext_iff];omega
  · rintro (h|h|h) <;> simp [Prod.ext_iff] at h <;>
      exact ⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem opening {n k : ℕ} {t : ℤ} (space : 5≤t ∧ t+3<n)
    (all : ∀ z, Replies (t+3) t z → Win n k (2,2) (t+3,t) z) :
    Win n (k+1) (2,2) (t+2,t+1) (t+1,t-1) := by
  have mv : WMove n (2,2) (t+2,t+1) (t+1,t-1) (2,2) (t+3,t) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
      (1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  have spec:=replies (n:=n) (u:=t+3) (v:=t) (by omega)
  rw [show t+1=t+3-2 by omega] at mv ⊢
  refine ⟨_,_,mv,Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have hz:=(spec z).1 bm
  exact ⟨by rcases hz with rfl|rfl|rfl <;> simp [Prod.ext_iff],all z hz⟩

/-- Replant over any real reply when the new queen destination is on the board. -/
theorem remount {n : ℕ} {u v f g : ℤ} (room : 3≤u ∧ u<n ∧ 2≤v ∧ v<n ∧ (7≤u ∨ 6≤v))
    (step : Replies u v (f,g)) (dst : f+2<n) :
    WMove n (2,2) (u,v) (f,g) (2,2) (f+2,g+1) := by
  simp only [Replies,Prod.mk.injEq] at step
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
  · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  · exact ⟨(1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  · exact ⟨(-1,0),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩

theorem floorWin {n : ℕ} {u b : ℤ} (room : 6≤u ∧ u+1<n)
    (inside : 0≤b ∧ b≤u-1) : Win n (u-2).toNat (2,2) (u,2) (b,0) := by
  let k:=(u-4).toNat
  rw [show (u-2).toNat=k+1+1 by dsimp [k];omega]
  have mv : WMove n (2,2) (u,2) (b,0) (2,2) (u+1,1) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      (1,-1),by decide,1,by decide,by simp,by intro j _ _;omega⟩
  have spec:=fun f g => @shape n (u-1) 2 2 b f g (by omega) (by omega)
  have alive:=@live n (u-1) 2 2 b (by omega) (by omega)
  rw [show u-1+2=u+1 by omega] at alive
  refine ⟨_,_,mv,Or.inr alive,?_⟩
  rintro ⟨f,g⟩ bm
  rw [← show u-1+2=u+1 by omega] at bm ⊢
  obtain ⟨rfl,lo,hi,_⟩:=(spec f g).1 bm
  exact ⟨by simp, joint (u:=u-1) (by omega) k 2 2 f (by omega) (by dsimp [k];omega)⟩

/-- The exact clock after j diagonally descending copies and s horizontal copies.
d counts the SW copies among the j. The black response to the current cut is free. -/
theorem paidFloor {n : ℕ} {t eps u b : ℤ} {j d s : ℕ} (face : Face n t eps)
    (_size : 5≤t) (width : u=t+3+j-2*d-s) (depth : t-j=2)
    (room : 6≤u ∧ u+1<n) (cell : 0≤b ∧ b≤u-1) (enough : 5≤2*(d:ℤ)+eps) :
    ((2*n-3-n/2:ℕ):ℤ)-(4+j+s)-(u-2)=2*(d:ℤ)+eps-5 ∧
    Win n (2*n-3-n/2-(4+j+s)) (2,2) (u,2) (b,0) := by
  unfold Face at face
  constructor
  · omega
  · exact liftBudget (floorWin room cell) (by omega)

/-- When the black king reaches file zero, move the queen from (3,v) to
(1,v+2). The horizontal units in the transposed rail are physical ranks. -/
theorem westWin {n : ℕ} {v g : ℤ} (room : 6≤v ∧ v+2<n) (inside : 0≤g ∧ g≤v) :
    Win n (v-1).toNat (2,2) (3,v) (0,g) := by
  let k:=(v-3).toNat
  have leg : WMove n (2,2) (v,3) (g,0) (2,2) (v+2,1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      (1,-1),by decide,2,by decide,by simp,?_⟩
    intro j _ _;simp [Prod.ext_iff];omega
  have a:=@live n v 2 2 g (by omega) (by omega)
  have sp:=fun f h => @shape n v 2 2 g f h (by omega) (by omega)
  have h : Win n (k+1+1) (2,2) (v,3) (g,0) := by
    refine ⟨_,_,leg,Or.inr a,?_⟩
    rintro ⟨f,b⟩ bm
    obtain ⟨rfl,lo,hi,_⟩:=(sp f b).1 bm
    exact ⟨by simp, joint (u:=v) (by omega) k 2 2 f (by omega) (by dsimp [k];omega)⟩
  rw [show (v-1).toNat=k+1+1 by dsimp [k];omega]
  exact swapWin h

private theorem afterLift {n h k : ℕ} {w q b : Sq} (p : After n h w q b) (le : h≤k) :
    After n k w q b :=
  ⟨p.1,fun z m => ⟨(p.2 z m).1,liftBudget (p.2 z m).2 le⟩⟩

private theorem loop {n : ℕ} (big : 11<n) (k : ℕ) (u v : ℤ) (p : ℕ)
    (geo : 3≤u ∧ 2≤v ∧ u+v<n ∧ (7≤u ∨ 6≤v)) (tm : (k:ℤ)=2*v+u-6+p) :
    After n k (2,2) (u,v) (u-2,v-1) := by
  induction k generalizing u v p with
  | zero => omega
  | succ k ih =>
    have spec:=replies (n:=n) (u:=u) (v:=v) (by omega)
    refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
    rintro ⟨f,g⟩ bm
    have ray:=(spec _).1 bm
    have parts:=ray
    simp only [Replies,Prod.mk.injEq] at parts
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    by_cases floor : g=0
    · subst g
      have row : v=2 := by omega
      subst v
      have old:=floorWin (n:=n) (u:=u) (b:=f) (by omega) (by omega)
      have le : (u-2).toNat≤k+1 := by omega
      exact liftBudget old le
    by_cases west : f=0
    · have wall : u=3 := by omega
      subst u;subst f
      have old:=westWin (n:=n) (v:=v) (g:=g) (by omega) (by omega)
      have le : (v-1).toNat≤k+1 := by omega
      exact liftBudget old le
    have wm:=remount (n:=n) (by omega) ray (by omega)
    refine ⟨_,_,wm,?_⟩
    change After n k (2,2) (f+2,g+1) (f,g)
    let bonus:=if f=u-3 ∧ g=v-2 then p+2 else p
    have nt : (k:ℤ)=2*(g+1)+(f+2)-6+bonus := by dsimp [bonus];split_ifs <;> omega
    by_cases away : 7≤f+2 ∨ 6≤g+1
    · have nxt:=ih (f+2) (g+1) bonus (by omega) nt
      simpa only [add_sub_cancel_right] using nxt
    · have short:=smallFloor (n:=n) (u:=f+2) (v:=g+1) big (by omega)
      simp only [add_sub_cancel_right] at short
      exact afterLift short (by omega)

/-- Full force to mate. No side callbacks. A west-only copy spends one
white move and reduces by one the remaining horizontal price. -/
theorem fundedTree {n : ℕ} {t eps u v : ℤ} {j d s : ℕ} (big : 11<n) (face : Face n t eps)
    (_size : 5≤t) (width : u=t+3+j-2*d-s) (depth : v=t-j)
    (inside : 3≤u ∧ 2≤v ∧ (7≤u ∨ 6≤v)) (enough : 5≤2*(d:ℤ)+eps) :
    After n (2*n-3-n/2-(4+j+s)) (2,2) (u,v) (u-2,v-1) := by
  unfold Face at face
  exact loop big _ u v (2*(d:ℤ)+eps-5).toNat (by omega) (by omega)

#print axioms fundedTree
#print axioms opening
#print axioms remount
#print axioms paidFloor
end OMA.S_oeis_a225551.SouthTurn