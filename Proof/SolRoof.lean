module
public import SolOpenPlans
public import SolEdgePlans

@[expose] public section

namespace OMA.S_oeis_a225551.WestClock
open KnightRun Shared EvenWindow DeepArrival
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

theorem shifted {n : ℕ} (a h r f y i j : ℤ)
    (geo : 1≤a ∧ 3≤r ∧ r<n ∧ a+h<n ∧ f+4≤h) (band : Band r f y) :
    BMove n (a+h-1,2) (a+1,r) (a+f,y) (a+i,j) ↔
      KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    have ne : (a+i,j)≠(a+1,r) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (a+1,r) (a+i,j) := fun line =>
      (safe.resolve_left ne) (defense_attack_box line ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [OnBoard] at on
    exact ⟨by simpa [KAdj,Prod.ext_iff] using adj,by omega⟩
  · rintro ⟨adj,p⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    exact ⟨by simp [OnBoard];omega,by simpa [KAdj,Prod.ext_iff] using adj,
      by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

end OMA.S_oeis_a225551.WestClock

namespace OMA.S_oeis_a225551.WestClock
open KnightRun Shared EvenWindow
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

/-- The bottom is physical. Both sides of the local base window are open. -/
theorem track {n : ℕ} (big : 11<n) (a r : ℤ) (ro : r=4 ∨ r=5) (s : ℕ)
    (h f y : ℤ) (room : 1≤a ∧ a+10<n ∧ h=8+s ∧ a+h<n ∧ f+2≤h ∧ a+h+f≤(n:ℤ)+1)
    (cell : Band r f y) : Win n (h+1).toNat (a+h,2) (a+1,r) (a+f,y) := by
  have cp:=cell
  unfold Band at cp
  induction s generalizing h f y with
  | zero =>
    have eq : h=8 := by omega
    subst h
    exact openBase _ _ _ _ (by omega) ro (by omega)
  | succ s ih =>
    by_cases near : h-f≤3
    · have meet:=openMeet (n:=n) (a+h) r (f-h) y (by omega) ro (by omega) (by omega)
      rw [show a+h+(f-h)=a+f by omega] at meet
      have mv : WMove n (a+h,2) (a+1,r) (a+f,y) (a+h,2) (a+h,r) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
          (1,0),by decide,(h-1).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
        intro j _ _;simp [Prod.ext_iff];omega
      exact liftBudget (show Win n (9+1) _ _ _ from ⟨_,_,mv,meet⟩) (by omega)
    · have mv : WMove n (a+h,2) (a+1,r) (a+f,y) (a+h-1,2) (a+1,r) := by
        left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
          by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
      have spec:=fun i j => shifted (n:=n) a h r f y i j (by omega) cell
      obtain ⟨i,j,can⟩:=trackLive (by omega) cell
      rw [show (h+1).toNat=((h-1)+1).toNat+1 by omega]
      refine ⟨_,_,mv,Or.inr ⟨_,(spec i j).2 can⟩,?_⟩
      rintro ⟨p,v⟩ bm
      let i:=p-a
      have eq : a+i=p := by dsimp [i];omega
      rw [←eq] at bm ⊢
      obtain ⟨adj,next⟩:=(spec i v).1 bm
      have bounds:=next
      unfold Band at bounds
      simp [KAdj,abs_le,Prod.ext_iff] at adj
      rw [show a+h-1=a+(h-1) by omega]
      exact ⟨by simp [Prod.ext_iff];omega, ih (h-1) i v (by omega) next bounds⟩

end OMA.S_oeis_a225551.WestClock

namespace OMA.S_oeis_a225551.SouthD4
open KnightRun Shared EvenWindow DeepArrival WestClock
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

private theorem shiftedZero {n : ℕ} (a h r f y i j : ℤ)
    (geo : 0≤a ∧ 3≤r ∧ r<n ∧ a+h<n ∧ f+4≤h) (band : Band r f y) :
    BMove n (a+h-1,2) (a+1,r) (a+f,y) (a+i,j) ↔
      KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    have ne : (a+i,j)≠(a+1,r) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (a+1,r) (a+i,j) := fun line =>
      (safe.resolve_left ne) (defense_attack_box line ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [OnBoard] at on
    exact ⟨by simpa [KAdj,Prod.ext_iff] using adj,by omega⟩
  · rintro ⟨adj,p⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    exact ⟨by simp [OnBoard];omega,by simpa [KAdj,Prod.ext_iff] using adj,
      by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩


theorem trackEdge {n : ℕ} (big : 13<n) (a r : ℤ) (ro : r=4 ∨ r=5) (s : ℕ)
    (h f y : ℤ) (room : a=0 ∧ r=5 ∧ a+10<n ∧ h=8+s ∧ a+h<n ∧ f+2≤h ∧ a+h+f≤(n:ℤ)+1)
    (cell : Band r f y) : Win n (h+1).toNat (a+h,2) (a+1,r) (a+f,y) := by
  have cp:=cell
  unfold Band at cp
  induction s generalizing h f y with
  | zero =>
    have eq : h=8 := by omega
    subst h
    obtain ⟨rfl,rfl,rest⟩:=room
    simpa using edgeBase (n:=n) f y big (by omega)
  | succ s ih =>
    by_cases near : h-f≤3
    · have meet:=openMeet (n:=n) (a+h) r (f-h) y (by omega) ro (by omega) (by omega)
      rw [show a+h+(f-h)=a+f by omega] at meet
      have mv : WMove n (a+h,2) (a+1,r) (a+f,y) (a+h,2) (a+h,r) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
          (1,0),by decide,(h-1).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
        intro j _ _;simp [Prod.ext_iff];omega
      exact liftBudget (show Win n (9+1) _ _ _ from ⟨_,_,mv,meet⟩) (by omega)
    · have mv : WMove n (a+h,2) (a+1,r) (a+f,y) (a+h-1,2) (a+1,r) := by
        left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
          by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
      have spec:=fun i j => shiftedZero (n:=n) a h r f y i j (by omega) cell
      obtain ⟨i,j,can⟩:=trackLive (by omega) cell
      rw [show (h+1).toNat=((h-1)+1).toNat+1 by omega]
      refine ⟨_,_,mv,Or.inr ⟨_,(spec i j).2 can⟩,?_⟩
      rintro ⟨p,v⟩ bm
      let i:=p-a
      have eq : a+i=p := by dsimp [i];omega
      rw [←eq] at bm ⊢
      obtain ⟨adj,next⟩:=(spec i v).1 bm
      have bounds:=next
      unfold Band at bounds
      simp [KAdj,abs_le,Prod.ext_iff] at adj
      rw [show a+h-1=a+(h-1) by omega]
      exact ⟨by simp [Prod.ext_iff];omega, ih (h-1) i v (by omega) next bounds⟩


theorem arrival {n : ℕ} (big : 13<n) (m X Y : ℤ)
    (space : 12≤ m ∧ m≤(n:ℤ)-2)
    (landing : 2≤ m+1-X ∧ m+1-X≤5 ∧ 0≤Y ∧ Y<5 ∧ m-X≠5-Y) :
    Win n (m-2).toNat (4,2) (m,5) (X,Y) := by
  let a : ℤ := (n:ℤ)-2-m
  let h := m-3
  let f := m+1-X
  have coords : a=(n:ℤ)-2-m ∧ h=m-3 ∧ f=m+1-X := ⟨rfl,rfl,rfl⟩
  have win : Win n (h+1).toNat (a+h,2) (a+1,5) (a+f,Y) := by
    by_cases edge : a=0
    · exact trackEdge big a 5 (Or.inr rfl) (h-8).toNat h f Y (by omega) (by unfold Band;omega)
    · exact track (by omega) a 5 (Or.inr rfl) (h-8).toNat h f Y (by omega) (by unfold Band;omega)
  have p:=FileMirror.rotateWin win
  simp only [FileMirror.rot] at p
  convert p using 1 <;> (try simp [Prod.ext_iff]) <;> omega
end OMA.S_oeis_a225551.SouthD4
