import Funded
namespace OMA.S_oeis_a225551.Upstream
open KnightRun StraightTurn CopyClock InteriorCopy
open EdgeBridge (After)
open private copy_step from InteriorCopy
open private escort from Delayed
open private plant_strip from Reflected
open private swapWhite from RunLib
open private queenOne from Ledger
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- Hold the east safe ray even when R extends far above both kings. -/
private theorem side5 {n : ℕ} {i h : ℤ} (board : 4 ≤ h ∧ h ≤ i ∧ i ≤ h+1 ∧ i < n)
    (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ C < i ∧ 3 ≤ R ∧ C+R+1 < n)
    (cash : i+2*C+R-5 ≤ k) : After n k (i,h) (C,R) (C-1,R-2) := by
  have spec := fun f g => @replies n (i,h) C R f g (Or.inl box.2.1)
  have live := (spec (C-1) (R-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨on,opt⟩ := (spec f g).1 bm
  have cell : Cell C R f g := by unfold Cell;simp [OnBoard] at on;omega
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases south : R=3
  · subst R
    exact liftBudget (strip_clock (by omega) (by omega) cell) (by unfold clock;omega)
  by_cases west : C=3
  · subst C
    have p : Cell R 3 g f := by unfold Cell at *;omega
    exact liftBudget (swapWin (strip_clock (n:=n) (i:=h) (h:=i) (by omega) (by omega) p)) (by unfold clock;omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1 < k := by omega
  have H := side5 board (k-1) (f+1) (g+2) (by omega) (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

private theorem shelf {n : ℕ} {i h C f : ℤ}
    (bounds : 6 ≤ h ∧ h ≤ i ∧ i < n)
    (box : 4 ≤ C ∧ C ≤ i+1 ∧ C+6 < n) (side : f=C-1 ∨ f=C-2) :
    Win n ((i+5).toNat) (i,h) (C,5) (f,2) := by
  let d := if f=C-1 then C+2 else C
  have alt : (f=C-1 ∧ d=C+2) ∨ (f=C-2 ∧ d=C) := by dsimp [d];split <;> omega
  have mv : WMove n (i,h) (C,5) (f,2) (i,h) (d,3) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
    rcases alt with ⟨_,D⟩|⟨_,D⟩
    · exact ⟨(1,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
        by intro j lo hi;simp [Prod.ext_iff];omega⟩
    · exact ⟨(0,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
        by intro j lo hi;simp [Prod.ext_iff];omega⟩
  have H := plant_strip (n:=n) (i:=i) (j:=h) (d:=d) (f:=f) (g:=2) (by omega) (by omega) (by omega) mv
  exact liftBudget H (by unfold clock;omega)

theorem side10 {n : ℕ} {i h : ℤ} (bounds : 4 ≤ h ∧ h ≤ i ∧ i ≤ h+1 ∧ 10 ≤ i+h ∧ i < n)
    (space : 16 < n) (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ 5 ≤ R ∧ C < i ∧ C+R+1 < n)
    (money : 16 ≤ 2*C+R ∧ h+2*C+R-10 ≤ k) :
    After n k (i,h) (C,R) (C-1,R-2) := by
  have spec := fun f g => @replies n (i,h) C R f g (by unfold rear;dsimp;omega)
  have live := (spec (C-1) (R-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨on,opt⟩ := (spec f g).1 bm
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases west : C=3
  · subst C
    have p : Cell R 3 g f := by unfold Cell;simp [OnBoard] at on;omega
    have H := swapWin (strip_clock (n:=n) (i:=h) (h:=i) (by omega) (by omega) p)
    apply liftBudget H
    unfold clock
    omega
  by_cases close : 2*C+R ≤ 18
  · have p : Cell C R f g := by unfold Cell;simp [OnBoard] at on;omega
    have d := escort (n:=n) (by omega) (by omega : 4 ≤ C ∧ 5 ≤ R ∧ 16 ≤ 2*C+R ∧ 2*C+R ≤ 18)
      (h-C).toNat i h f g (by omega) (by simp only [abs_le];omega) p
    exact liftBudget d (by omega)
  by_cases land : R=5 ∧ g=2
  · obtain ⟨rfl,rfl⟩ := land
    exact liftBudget (shelf (by omega) (by omega) (by omega)) (by omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1 < k := by omega
  have H := side10 bounds space (k-1) (f+1) (g+2) (by omega)
    (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k


/-- At a turning reply take the cheaper mounted orientation. The west
displacement is shortened by a diagonal queen step. In swapped coordinates
an idle queen is kept in place by spending one legal king step instead. -/
theorem paid_turn {n a c r D : ℕ} (board : a < n ∧ c+r+1 < n ∧ (16 < n ∨ min c r ≤ 4))
    (walls : 3 ≤ c ∧ 3 ≤ r ∧ min c r < a) (saved : min c r ≤ D+10) :
    Win n (a+c+r+D) ((a:ℤ),(a:ℤ)) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  have pt : Cell (c:ℤ) r ((c:ℤ)-2) ((r:ℤ)-1) := by unfold Cell;omega
  by_cases thin : r=3
  · subst r
    exact liftBudget (strip_clock (by omega) (by omega) pt) (by unfold clock;omega)
  by_cases thin' : c=3
  · subst c
    have p : Cell (r:ℤ) 3 ((r:ℤ)-1) ((3:ℤ)-2) := by unfold Cell;omega
    exact liftBudget (swapWin (strip_clock (n:=n) (i:=a) (h:=a) (by omega) (by omega) p)) (by unfold clock;omega)
  let k:=a+c+r+D-1
  rw [show a+c+r+D=k+1 by dsimp [k];omega]
  by_cases file : c ≤ r
  · let C : ℤ := (c:ℤ)-1
    let R : ℤ := (r:ℤ)+1
    have mv : WMove n ((a:ℤ),(a:ℤ)) (c,r) ((c:ℤ)-2,(r:ℤ)-1) (a,a) (C,R) := by
      convert (queenOne (n:=n) (w:=((a:ℤ),(a:ℤ))) (q:=((c:ℤ),(r:ℤ))) (b:=((c:ℤ)-2,(r:ℤ)-1))
        (u:= -1) (v:=1) (by decide) (by simp [OnBoard];omega) (by simp [Prod.ext_iff];omega)) using 1 <;> simp [C,R,Prod.ext_iff] <;> omega
    refine ⟨_,_,mv,?_⟩
    change After n k _ _ _
    have p : After n k ((a:ℤ),(a:ℤ)) (C,R) (C-1,R-2) := by
      by_cases low : c ≤ 5
      · apply side5 (by omega) <;> (try dsimp [C,R,k]) <;> omega
      · apply side10 (by omega) (by omega) <;> (try dsimp [C,R,k]) <;> omega
    convert p using 1 <;> simp [C,R,Prod.ext_iff] <;> omega
  · have mv := @switch_step n ((a:ℤ),(a:ℤ)) ((a:ℤ)-1,(a:ℤ)) c r
        (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (Or.inr (by dsimp;omega))
    have tail : After n k ((a:ℤ),(a:ℤ)-1) (r,c) ((r:ℤ)-1,(c:ℤ)-2) := by
      by_cases low : r ≤ 4
      · apply side5 (by omega) <;> (try dsimp [k]) <;> omega
      · apply side10 (by omega) (by omega) <;> (try dsimp [k]) <;> omega
    exact swapWin (show Win n (k+1) ((a:ℤ),(a:ℤ)) (r,c) ((r:ℤ)-1,(c:ℤ)-2) from
      ⟨_,_,by exact swapWhite mv,tail⟩)
#print axioms paid_turn
end OMA.S_oeis_a225551.Upstream
