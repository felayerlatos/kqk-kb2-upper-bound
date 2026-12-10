import EastReply
namespace OMA.S_oeis_a225551.DiagonalRoot
open KnightRun Shared
set_option linter.unnecessarySeqFocus false

/-- With Kb2 played the white king is below all candidate destinations.
The queen's full rays therefore characterize safety on this one step. -/
private theorem localBlack {n : ℕ} (t a b i j : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (spot : -1≤a ∧ a≤0 ∧ -1≤b ∧ b≤2) :
    BMove n (1,1) (t+2,t+1) (t+a,t+b) (t+i,t+j) ↔
    (a ≤ i + 1 ∧ i ≤ a + 1 ∧ b ≤ j + 1 ∧ j ≤ b + 1 ∧ (i ≠ a ∨ j ≠ b)) ∧
    (i≠2 ∧ j≠1 ∧ i-j≠1 ∧ i+j≠3) := by
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    simp [KAdj,abs_le,Prod.ext_iff] at adj
    have ne : (t+i,t+j)≠(t+2,t+1) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (t+2,t+1) (t+i,t+j) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (by dsimp;omega))
    simp [DefenseLine] at miss
    omega
  · rintro ⟨adj,lines⟩
    exact ⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

private theorem king {n : ℕ} (t a b : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (spot : -1≤a ∧ a≤0 ∧ -1≤b ∧ b≤2) :
    WMove n (0,0) (t+2,t+1) (t+a,t+b) (1,1) (t+2,t+1) := by
  left;exact ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff];omega,
    by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩

def southwestCells (t : ℤ) (z : Sq) := z=(t-2,t-2) ∨ z=(t-2,t-1) ∨ z=(t-2,t) ∨ z=(t-1,t) ∨ z=(t,t-2) ∨ z=(t,t)

theorem southwestStep {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) (z : Sq) :
    BMove n (1,1) (t+2,t+1) (t-1,t-1) z ↔ southwestCells t z := by
  rcases z with ⟨x,y⟩
  have h:=localBlack (n:=n) t (-1) (-1) (x-t) (y-t) even size (by omega)
  rw [show t+(x-t)=x by omega,show t+(y-t)=y by omega] at h
  simp only [show t+(-1)=t-1 by omega,show t+(-1)=t-1 by omega] at h
  rw [h]
  simp [southwestCells,Prod.ext_iff];omega

theorem southwestCut {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (finish : ∀ z, southwestCells t z → Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t-1) := by
  have mv:=king (n:=n) t (-1) (-1) even size (by omega)
  simp only [show t+(-1)=t-1 by omega,show t+(-1)=t-1 by omega] at mv
  have sh:=southwestStep t even size
  rw [show 2*n-3-n/2-1=(2*n-3-n/2-2)+1 by omega]
  refine ⟨_,_,mv,Or.inr ⟨_,(sh _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have cell:=(sh z).1 bm
  exact ⟨by rcases cell with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] <;> omega,finish z cell⟩

def middleCells (t : ℤ) (z : Sq) := z=(t-1,t-1) ∨ z=(t-1,t) ∨ z=(t+1,t-1)

theorem middleStep {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) (z : Sq) :
    BMove n (1,1) (t+2,t+1) (t,t) z ↔ middleCells t z := by
  rcases z with ⟨x,y⟩
  have h:=localBlack (n:=n) t (0) (0) (x-t) (y-t) even size (by omega)
  rw [show t+(x-t)=x by omega,show t+(y-t)=y by omega] at h
  simp only [show t+(0)=t by omega,show t+(0)=t by omega] at h
  rw [h]
  simp [middleCells,Prod.ext_iff];omega

theorem middleCut {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (finish : ∀ z, middleCells t z → Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t,t) := by
  have mv:=king (n:=n) t (0) (0) even size (by omega)
  simp only [show t+(0)=t by omega,show t+(0)=t by omega] at mv
  have sh:=middleStep t even size
  rw [show 2*n-3-n/2-1=(2*n-3-n/2-2)+1 by omega]
  refine ⟨_,_,mv,Or.inr ⟨_,(sh _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have cell:=(sh z).1 bm
  exact ⟨by rcases cell with rfl|rfl|rfl <;> simp [Prod.ext_iff] <;> omega,finish z cell⟩

def upperWestCells (t : ℤ) (z : Sq) := z=(t-2,t+2) ∨ z=(t-2,t+3) ∨ z=(t-1,t+3) ∨ z=(t,t+2)

theorem upperWestStep {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) (z : Sq) :
    BMove n (1,1) (t+2,t+1) (t-1,t+2) z ↔ upperWestCells t z := by
  rcases z with ⟨x,y⟩
  have h:=localBlack (n:=n) t (-1) (2) (x-t) (y-t) even size (by omega)
  rw [show t+(x-t)=x by omega,show t+(y-t)=y by omega] at h
  simp only [show t+(-1)=t-1 by omega,show t+(2)=t+2 by omega] at h
  rw [h]
  simp [upperWestCells,Prod.ext_iff];omega

theorem upperWestCut {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (finish : ∀ z, upperWestCells t z → Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t+2) := by
  have mv:=king (n:=n) t (-1) (2) even size (by omega)
  simp only [show t+(-1)=t-1 by omega,show t+(2)=t+2 by omega] at mv
  have sh:=upperWestStep t even size
  rw [show 2*n-3-n/2-1=(2*n-3-n/2-2)+1 by omega]
  refine ⟨_,_,mv,Or.inr ⟨_,(sh _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have cell:=(sh z).1 bm
  exact ⟨by rcases cell with rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] <;> omega,finish z cell⟩

def upperCells (t : ℤ) (z : Sq) := z=(t-1,t+2) ∨ z=(t-1,t+3) ∨ z=(t+1,t+3)

theorem upperStep {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) (z : Sq) :
    BMove n (1,1) (t+2,t+1) (t,t+2) z ↔ upperCells t z := by
  rcases z with ⟨x,y⟩
  have h:=localBlack (n:=n) t (0) (2) (x-t) (y-t) even size (by omega)
  rw [show t+(x-t)=x by omega,show t+(y-t)=y by omega] at h
  simp only [show t+(0)=t by omega,show t+(2)=t+2 by omega] at h
  rw [h]
  simp [upperCells,Prod.ext_iff];omega

theorem upperCut {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (finish : ∀ z, upperCells t z → Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t,t+2) := by
  have mv:=king (n:=n) t (0) (2) even size (by omega)
  simp only [show t+(0)=t by omega,show t+(2)=t+2 by omega] at mv
  have sh:=upperStep t even size
  rw [show 2*n-3-n/2-1=(2*n-3-n/2-2)+1 by omega]
  refine ⟨_,_,mv,Or.inr ⟨_,(sh _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have cell:=(sh z).1 bm
  exact ⟨by rcases cell with rfl|rfl|rfl <;> simp [Prod.ext_iff] <;> omega,finish z cell⟩
end OMA.S_oeis_a225551.DiagonalRoot
