import EvenTight
namespace OMA.S_oeis_a225551.EvenShared
open KnightRun Shared
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Walls (t u v : ℤ) := (u=t ∧ v=t+1) ∨ (u=t+1 ∧ v=t)

def Eight (u v : ℤ) (z : Sq) :=
  z=(u-4,v-3) ∨ z=(u-4,v-2) ∨ z=(u-4,v-1) ∨ z=(u-3,v-1) ∨
  z=(u-2,v-3) ∨ z=(u-2,v-1) ∨ z=(u-3,v-2) ∨ z=(u-1,v-3)

theorem plant {n : ℕ} (t u v : ℤ) (room : t+2<n) (sz : 5≤t)
    (wall : Walls t u v) :
    WMove n (1,1) (t+2,t+1) (u-2,v-1) (1,1) (u,v) := by
  rcases wall with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals right;refine ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,?_⟩
  · exact ⟨(-1,0),by decide,2,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff] <;> omega,by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · exact ⟨(-1,-1),by decide,1,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff] <;> omega,by intro j _ _;omega⟩

theorem firstBlack {n : ℕ} (u v : ℤ) (room : 6≤u ∧ 6≤v ∧ u<n ∧ v<n) (z : Sq) :
    BMove n (1,1) (u,v) (u-2,v-1) z ↔ SouthTurn.Replies u v z := by
  rcases z with ⟨f,g⟩
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(u,v) := by simp [Prod.ext_iff] <;> omega
    have miss : ¬DefenseLine (u,v) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (by dsimp;omega))
    simp [DefenseLine] at miss
    simp [SouthTurn.Replies,Prod.ext_iff] <;> omega
  · rintro (eq|eq|eq) <;> simp only [Prod.mk.injEq] at eq <;> obtain ⟨rfl,rfl⟩:=eq <;>
      exact ⟨by simp [OnBoard] <;> omega,by simp [KAdj,Prod.ext_iff,abs_le] <;> omega,
        by simp [Prod.ext_iff] <;> omega,by simp [KAdj,Prod.ext_iff,abs_le] <;> omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine] <;> omega))⟩

theorem advance {n : ℕ} (u v f g : ℤ) (room : 6≤u ∧ 6≤v ∧ u<n ∧ v<n)
    (p : SouthTurn.Replies u v (f,g)) :
    WMove n (1,1) (u,v) (f,g) (2,2) (u,v) := by
  simp [SouthTurn.Replies,Prod.ext_iff] at p
  left;exact ⟨rfl,by simp [OnBoard] <;> omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff] <;> omega,
    by simp [Prod.ext_iff] <;> omega,by simp [KAdj,Prod.ext_iff,abs_le] <;> omega⟩

theorem secondBlack {n : ℕ} (u v f g : ℤ) (room : 6≤u ∧ 6≤v ∧ u<n ∧ v<n)
    (p : SouthTurn.Replies u v (f,g)) :
    (∃ z, BMove n (2,2) (u,v) (f,g) z) ∧
    ∀ z, BMove n (2,2) (u,v) (f,g) z → z≠(u,v) ∧ Eight u v z := by
  constructor
  · rcases p with eq|eq|eq
    all_goals simp only [Prod.mk.injEq] at eq;obtain ⟨rfl,rfl⟩:=eq
    · use (u-3,v-1)
      exact ⟨by simp [OnBoard] <;> omega,by simp [KAdj,Prod.ext_iff,abs_le],by simp [Prod.ext_iff] <;> omega,
        by simp [KAdj,Prod.ext_iff,abs_le] <;> omega,Or.inr (centre_not_attacked (by simp [DefenseLine] <;> omega))⟩
    all_goals
      use (u-2,v-1)
      exact ⟨by simp [OnBoard] <;> omega,by simp [KAdj,Prod.ext_iff,abs_le] <;> omega,by simp [Prod.ext_iff] <;> omega,
        by simp [KAdj,Prod.ext_iff,abs_le] <;> omega,Or.inr (centre_not_attacked (by simp [DefenseLine] <;> omega))⟩
  · rintro ⟨x,y⟩ ⟨_,adj,_,_,safe⟩
    simp [SouthTurn.Replies,Prod.ext_iff] at p
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (x,y)≠(u,v) := by simp [Prod.ext_iff] <;> omega
    have miss : ¬DefenseLine (u,v) (x,y) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (by dsimp;omega))
    simp [DefenseLine] at miss
    refine ⟨ne,?_⟩
    have xs : x=u-4 ∨ x=u-3 ∨ x=u-2 ∨ x=u-1 ∨ x=u := by omega
    have ys : y=v-3 ∨ y=v-2 ∨ y=v-1 ∨ y=v := by omega
    rcases xs with rfl|rfl|rfl|rfl|rfl <;> rcases ys with rfl|rfl|rfl|rfl <;>
      simp_all [Eight,Prod.ext_iff] <;> omega
end OMA.S_oeis_a225551.EvenShared
