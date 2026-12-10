import ApproachGeom
import WindowPlans
namespace OMA.S_oeis_a225551.EvenWindow
open KnightRun Shared StraightTurn DeepArrival
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

/-- The invariant h+f≤n+1 reserves the room behind the white king exactly
on those branches that actually approach it. -/
theorem timed {n : ℕ} (big : 11<n) (r : ℤ) (ro : r=3 ∨ r=5)
    (a : ℕ) (h f y : ℤ) (geom : h=8+a ∧ h<n ∧ f+2≤h ∧ h+f≤(n:ℤ)+1)
    (cell : Band r f y) : Win n (h+price r).toNat (h,2) (1,r) (f,y) := by
  have cp:=cell
  unfold Band at cp
  have pr : -1≤price r ∧ price r≤1 := by unfold price;split <;> omega
  induction a generalizing h f y with
  | zero =>
    have hh : h=8 := by omega
    subst h
    exact baseEnd big r f y ro (by omega)
  | succ a ih =>
    by_cases near : h-f≤3
    · have meet:=contact (n:=n) h r (f-h) y (by omega) ro (by omega) (by omega)
      rw [show h+(f-h)=f by omega] at meet
      have mv : WMove n (h,2) (1,r) (f,y) (h,2) (h,r) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
          (1,0),by decide,(h-1).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
        intro j _ _;simp [Prod.ext_iff];omega
      have won : Win n ((8+price r).toNat+1) (h,2) (1,r) (f,y) := ⟨_,_,mv,meet⟩
      exact liftBudget won (by omega)
    · have mv : WMove n (h,2) (1,r) (f,y) (h-1,2) (1,r) := by
        left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff];omega,
          by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
      have spec:=fun i j => @trackReplies n h r f y i j (by omega) cell
      obtain ⟨i,j,can⟩:=trackLive (by omega) cell
      rw [show (h+price r).toNat=(h-1+price r).toNat+1 by omega]
      refine ⟨_,_,mv,Or.inr ⟨(i,j),(spec i j).2 can⟩,?_⟩
      rintro ⟨p,q⟩ bm
      obtain ⟨adj,next⟩:=(spec p q).1 bm
      have bounds:=next
      unfold Band at bounds
      simp [KAdj,abs_le,Prod.ext_iff] at adj
      exact ⟨by simp [Prod.ext_iff];omega,ih (h-1) p q (by omega) next bounds⟩

/-- All three continuations on the penultimate queen file. On 10 the isolated
window uses the real available board room and can choose a different supporting move. -/
theorem wing {n : ℕ} (evenSize : n=10 ∨ 12≤n) (r f y : ℤ) (ro : r=3 ∨ r=5)
    (rays : (f=2 ∧ y=r-2) ∨ (f=4 ∧ y=r-2) ∨ (f=4 ∧ y=r-1)) :
    Win n ((n:ℤ)-3+price r).toNat (2,2) ((n:ℤ)-2,r) ((n:ℤ)-1-f,y) := by
  have position : Win n ((n:ℤ)-3+price r).toNat ((n:ℤ)-3,2) (1,r) (f,y) := by
    rcases evenSize with rfl|big
    · exact tenEnd r f y ro rays
    · apply timed (by omega) r ro ((n:ℤ)-11).toNat _ _ _ (by omega)
      unfold Band;omega
  have phys:=FileMirror.rotateWin position
  change Win n _ ((n:ℤ)-1-((n:ℤ)-3),2) ((n:ℤ)-1-1,r) ((n:ℤ)-1-f,y) at phys
  convert phys using 1 <;> simp [Prod.ext_iff] <;> omega

/-- A single black turn immediately following the queen's placement, already charged. -/
theorem gate {n : ℕ} (size : n=10 ∨ 12≤n) (r : ℤ) (ro : r=3 ∨ r=5) :
    After n ((n:ℤ)-3+price r).toNat (2,2) ((n:ℤ)-2,r) ((n:ℤ)-4,r-1) := by
  have spec:=SouthTurn.replies (n:=n) (u:=(n:ℤ)-2) (v:=r) (by omega)
  rw [show (n:ℤ)-4=(n:ℤ)-2-2 by omega]
  refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  rcases z with ⟨x,y⟩
  have shape:=(spec _).1 bm
  simp [SouthTurn.Replies,Prod.ext_iff] at shape
  have h:=wing size r ((n:ℤ)-1-x) y ro (by omega)
  rw [show (n:ℤ)-1-((n:ℤ)-1-x)=x by omega] at h
  exact ⟨by simp [Prod.ext_iff];omega,h⟩

#print axioms timed
#print axioms gate
end OMA.S_oeis_a225551.EvenWindow