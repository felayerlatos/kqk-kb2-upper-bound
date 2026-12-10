import RoofPlans
import RoofGeom
namespace OMA.S_oeis_a225551.WestClock
open KnightRun Shared EvenWindow DeepArrival
open EdgeBridge (After)
open private defense_attack_box from SharedRail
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
        left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff];omega,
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

theorem roof {n : ℕ} (big : 11<n) (u r : ℤ) (room : 3≤u ∧ u≤(n:ℤ)-3)
    (rank : r=5 ∨ (r=4 ∧ 8≤u)) :
    After n u.toNat (2,2) (u,r) (u-2,r-1) := by
  by_cases small : u≤9
  · exact smallRoof _ _ big (by omega)
  have spec:=SouthTurn.replies (n:=n) (u:=u) (v:=r) (by omega)
  refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
  rintro ⟨x,y⟩ bm
  have shape:=(spec _).1 bm
  simp [SouthTurn.Replies,Prod.ext_iff] at shape
  let a:ℤ:=(n:ℤ)-2-u
  let f:=u+1-x
  have limits : a=(n:ℤ)-2-u ∧ f=u+1-x := ⟨rfl,rfl⟩
  have p:=track big a r (by omega) (u-9).toNat (u-1) f y (by omega) (by unfold Band;omega)
  have rot:=FileMirror.rotateWin p
  simp only [FileMirror.rot] at rot
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  convert rot using 1 <;> (try simp [Prod.ext_iff]) <;> omega

#print axioms roof
end OMA.S_oeis_a225551.WestClock
