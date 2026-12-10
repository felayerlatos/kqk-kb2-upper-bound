import SquareTen
namespace OMA.S_oeis_a225551.DiagonalRoot
open KnightRun Shared EvenShared
open private Pay straight sideways from EvenShared
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000

/-- Recheck the eight legal placements and their clocks for a square wall. -/
private theorem squareFifth {n : ℕ} (t u v : ℤ) (even : (n:ℤ)=2*t) (size : 6≤t)
    (wall : u=t+1 ∧ v=t+1) (z : Sq) (path : Eight u v z) :
    Win n (2*n-3-n/2-4) (2,2) (u,v) z := by
  rcases path with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply straight (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,-1),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply sideways (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,3,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (0,-1),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply sideways (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,-1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply sideways (t:=t) (Or.inl even) size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (0,-1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩


theorem square {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t-1,t) := by
  have mv : WMove n (1,1) (t+2,t+1) (t-1,t) (1,1) (t+1,t+1) := by
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,by intro j _ _;omega⟩
  rw [show 2*n-3-n/2-2=(2*n-3-n/2-3)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  let u:=t+1
  let v:=t+1
  have coords : u=t+1 ∧ v=t+1 := ⟨rfl,rfl⟩
  have target : After n (2*n-3-n/2-3) (1,1) (u,v) (u-2,v-1) := by
    by_cases large : 6≤t
    · have geo : 6≤u ∧ 6≤v ∧ u<n ∧ v<n := by omega
      have spec:=firstBlack u v geo
      refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
      rintro ⟨f,g⟩ bm
      have p:=(spec _).1 bm
      have can:=advance u v f g geo p
      obtain ⟨live,all⟩:=secondBlack u v f g geo p
      refine ⟨by rcases p with h|h|h <;> simp [h,Prod.ext_iff],?_⟩
      rw [show 2*n-3-n/2-3=(2*n-3-n/2-4)+1 by omega]
      refine ⟨_,_,can,Or.inr live,?_⟩
      intro z m
      obtain ⟨safe,route⟩:=all z m
      exact ⟨safe,squareFifth t u v even large coords z route⟩
    · have sz : n=10 := by omega
      have mid : t=5 := by omega
      subst n;subst t
      exact ten6_6
  change After n (2*n-3-n/2-3) (1,1) (t+1,t+1) (t-1,t)
  change After n (2*n-3-n/2-3) (1,1) (t+1,t+1) (t+1-2,t+1-1) at target
  rwa [show t+1-2=t-1 by omega,show t+1-1=t by omega] at target

/-- A two-square diagonal queen slide. Transpose all pieces in the
cornerCopy invocation, including the prior queen location. -/
theorem inner {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t-2,t-2) := by
  let k:=2*n-3-n/2-3
  have tail:=cornerCopy (n:=n) (by omega) (Or.inr (rfl:(1:ℤ)=1)) k (t-1) t
    (by omega) (by omega) (by dsimp [k] <;> omega)
  rw [show t-1-1=t-2 by omega] at tail
  have mv : WMove n (1,1) (t+1,t+2) (t-2,t-2) (1,1) (t-1,t) := by
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,-1),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  have won : Win n (k+1) (1,1) (t+1,t+2) (t-2,t-2) := ⟨_,_,mv,tail⟩
  have h:=swapWin won
  rwa [show k+1=2*n-3-n/2-2 by dsimp [k] <;> omega] at h

#print axioms square
#print axioms inner
end OMA.S_oeis_a225551.DiagonalRoot
