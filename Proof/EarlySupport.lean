import CopyClock

namespace OMA.S_oeis_a225551.EarlySupport
open StraightTurn TimedHandoff KnightRun DeepArrival InteriorCopy CopyClock AlignedHandoff
open EdgeBridge (After)
open private edge copy_step from InteriorCopy
open private joint_after from CopyClock
open private swapWhite from RunLib

/-- A king move can mount the transposed copy strategy while leaving the queen fixed. -/
theorem switch_down {n k : ℕ} {i h C R : ℤ}
    (board : 4 ≤ i ∧ i < h ∧ 5 ≤ h ∧ h < n)
    (box : 4 ≤ C ∧ 4 ≤ R ∧ C+R < i+h-1 ∧ C+R+1 < n)
    (money : h+2*R+C-7 ≤ k) :
    Win n k (i,h) (C,R) (C-2,R-1) := by
  have mv := @switch_step n (i,h) (i,h-1) C R
    (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff];omega)
    (by unfold rear;dsimp;omega)
  have start : Track R C R C 0 0 0 := by unfold Track;omega
  have pay : Pays (h-1) i R C k := uniform_pay (by omega) (by omega)
  cases k with
  | zero => omega
  | succ k =>
    have H := joint_after (n:=n) (by omega : 4 ≤ h-1 ∧ h-1 < n ∧ 4 ≤ i ∧ i < n)
      (by omega) pay R C 0 0 0 start k (by omega)
    have sw : Win n (k+1) (h,i) (R,C) (R-1,C-2) :=
      ⟨(h-1,i),(R,C),swapWhite mv,H⟩
    exact swapWin sw

/-- Before the first northwest reply only S and SW are copied. Each lowers R. -/
theorem first_turn {n : ℕ} {i h : ℤ} (board : 4 ≤ i ∧ i < h ∧ 5 ≤ h ∧ h < n)
    (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ 3 ≤ R ∧ C+R < i+h-1 ∧ C+R+1 < n)
    (cash : h+R+3 ≤ k ∧ h+2*R+C-7 ≤ k) :
    After n k (i,h) (C,R) (C-1,R-2) := by
  have spec := fun f g => @replies n (i,h) C R f g (by unfold rear;dsimp;omega)
  have live := (spec (C-1) (R-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨on,opt⟩ := (spec f g).1 bm
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases cut : C=3 ∨ R=3
  · have cell : Cell C R f g := by unfold Cell;simp [OnBoard] at on;omega
    exact liftBudget (edge (M:=h.toNat) (by omega) (by omega) (by omega) cell cut) (by omega)
  by_cases turn : f=C-2 ∧ g=R-1
  · obtain ⟨rfl,rfl⟩ := turn
    exact switch_down board (by omega) (by omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1 < k := by omega
  have H := first_turn board (k-1) (f+1) (g+2) (by omega) (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

def Covered (n c r t : ℕ) (i x y : ℤ) : Prop :=
  i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ y ≤ x ∧
  3 ≤ t ∧ x+1 ≤ t+y ∧ x+y+4<n ∧ 2*y ≤ x+t

theorem win {n c r t : ℕ} {i x y : ℤ} (top : r+4<n) (cov : Covered n c r t i x y) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨same,col,row,hx,hy,_,ht,time,span,bill⟩ := cov
  subst i
  let k := 2*c+r-t-1
  have eq : 2*c+r-t=k+1 := by dsimp [k];omega
  rw [eq]
  have mv : WMove n (x,(r:ℤ)+1) (c,r) (x,y) (x,(r:ℤ)+1) (x+1,y+2) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,-1),by decide,t-1,by omega,by simp [Prod.ext_iff];omega,
      by intro j lo hi;simp [Prod.ext_iff];omega⟩
  refine ⟨_,_,mv,?_⟩
  have H := first_turn (n:=n) (i:=x) (h:=(r:ℤ)+1) (by omega) k (x+1) (y+2)
    (by omega) (by dsimp [k];omega)
  change After n k _ _ (x,y)
  simpa only [add_sub_cancel_right] using H

theorem reachable_wedge {n x y t : ℕ} (low : 4 ≤ x ∧ 3 ≤ y ∧ y ≤ x)
    (time : 3 ≤ t ∧ x+1 ≤ t+y ∧ 2*y ≤ x+t)
    (room : x+t+4 < n) (top : y+t+1+4 < n) (span : x+y+4 < n) :
    Chase n (x+t) (y+t+1) t ((x:ℤ),(y:ℤ)+t+2) (x,y) ∧
    Win n (2*(x+t)+(y+t+1)-t) ((x:ℤ),(y:ℤ)+t+2) (x+t,y+t+1) (x,y) := by
  have rel := turn (c:=x+t) (r:=y+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) (by omega) rel
  constructor
  · convert path using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega
  · have H := win (c:=x+t) (r:=y+t+1) (t:=t) (i:=(x:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ))
      (n:=n) top (by unfold Covered;omega)
    convert H using 1 <;> (try simp [Prod.ext_iff]); omega

/-- The old joint clock really rejects the new layers: a zero-SW route ends at (3,5). -/
theorem old_bill_fails {x y t : ℕ} (low : 4 ≤ x ∧ 3 ≤ y) (gap : t+1<y) :
    ¬Pays (x:ℤ) ((y:ℤ)+t+2) ((x:ℤ)+1) ((y:ℤ)+2) (2*(x+t)+(y+t+1)-t) := by
  intro paid
  have route : Track ((x:ℤ)+1) ((y:ℤ)+2) 3 5 ((x:ℤ)-2) ((x:ℤ)+y-5) 0 := by
    unfold Track;omega
  have H := paid 3 5 _ _ _ route (Or.inl rfl)
  simp [clock] at H
  omega

/-- One fixed board and pair (x,y) per k, with a number of newly paid
arrival times growing linearly in k. -/
theorem interval {k t : ℕ} (size : 5 ≤ k) (times : k+1 ≤ t ∧ t ≤ 2*k-3) :
    let x := 3*k-1
    let y := 2*k
    let n := 6*k+6
    Chase n (x+t) (y+t+1) t ((x:ℤ),(y:ℤ)+t+2) (x,y) ∧
    Win n (2*(x+t)+(y+t+1)-t) ((x:ℤ),(y:ℤ)+t+2) (x+t,y+t+1) (x,y) ∧
    ¬Pays (x:ℤ) ((y:ℤ)+t+2) ((x:ℤ)+1) ((y:ℤ)+2) (2*(x+t)+(y+t+1)-t) := by
  dsimp only
  obtain ⟨arrival,mate⟩ := reachable_wedge (n:=6*k+6) (x:=3*k-1) (y:=2*k) (t:=t)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨arrival,mate,old_bill_fails (by omega) (by omega)⟩

/-- A black king on rank 2 permits an immediate third-rank seal after S or SW. -/
theorem seal_third {n : ℕ} {i h C f : ℤ}
    (bounds : 4 ≤ i ∧ i < h ∧ 6 ≤ h ∧ h < n)
    (box : 4 ≤ C ∧ C ≤ i+1 ∧ C+6 < n) (side : f=C-1 ∨ f=C-2) :
    Win n ((h+4).toNat) (i,h) (C,5) (f,2) := by
  let d := if f=C-1 then C+2 else C
  have alt : (f=C-1 ∧ d=C+2) ∨ (f=C-2 ∧ d=C) := by dsimp [d];split <;> omega
  have mv : WMove n (i,h) (C,5) (f,2) (i,h) (d,3) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
    rcases alt with ⟨_,D⟩|⟨_,D⟩
    · exact ⟨(1,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
        by intro j lo hi;simp [Prod.ext_iff];omega⟩
    · exact ⟨(0,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
        by intro j lo hi;simp [Prod.ext_iff];omega⟩
  have cell : Cell d 3 f 2 := by unfold Cell;omega
  have spec := fun a b => @cage_move n d 3 i h f 2 a b (by omega) (by omega) (by omega) cell
  obtain ⟨a,b,live⟩ := cage_live (by omega : 3 ≤ d) (by decide) cell
  rw [show (h+4).toNat=(h+3).toNat+1 by omega]
  refine ⟨_,_,mv,Or.inr ⟨(a,b),(spec a b).2 live⟩,?_⟩
  rintro ⟨j,l⟩ bm
  obtain ⟨_,p⟩ := (spec j l).1 bm
  refine ⟨by unfold Cell at p;simp [Prod.ext_iff];omega,?_⟩
  exact liftBudget (strip_clock (by omega) (by omega) p) (by unfold clock;omega)

/-- Before sealing, the queen stays at R≥5. Only SW can enter the expensive west
exit (3,5) from R≥5, and that copy has already reduced 2C+R by three. -/
theorem before_seal {n : ℕ} {i h : ℤ} (bounds : 4 ≤ i ∧ i < h ∧ 6 ≤ h ∧ h < n)
    (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ 5 ≤ R ∧ C ≤ i+1 ∧ C+R < i+h ∧ C+R+1 < n)
    (money : h+2*C+R-8+(if C=3 ∧ R=5 then 1 else 0) ≤ k) :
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
    split at money <;> omega
  by_cases land : R=5 ∧ g=2
  · obtain ⟨rfl,rfl⟩ := land
    exact liftBudget (seal_third bounds (by omega) (by omega)) (by split at money <;> omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1<k := by split at money <;> omega
  have H := before_seal bounds (k-1) (f+1) (g+2) (by omega)
    (by split at money <;> split <;> omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

theorem gate_win {n c r t : ℕ} {i x y : ℤ} (top : r+4<n)
    (gate : i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ 2 ≤ t ∧
      x+1 ≤ t+y ∧ x+y+4<n ∧ y ≤ t+2) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨eq,col,row,hx,hy,ht,time,span,bill⟩ := gate
  subst i
  let k := 2*c+r-t-1
  rw [show 2*c+r-t=k+1 by dsimp [k];omega]
  have mv : WMove n (x,(r:ℤ)+1) (c,r) (x,y) (x,(r:ℤ)+1) (x+1,y+2) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,-1),by decide,t-1,by omega,by simp [Prod.ext_iff];omega,
      by intro j lo hi;simp [Prod.ext_iff];omega⟩
  refine ⟨_,_,mv,?_⟩
  change After n k _ _ (x,y)
  have H := before_seal (n:=n) (i:=x) (h:=(r:ℤ)+1) (by omega) k (x+1) (y+2)
    (by omega) (by dsimp [k];split <;> omega)
  simpa only [add_sub_cancel_right] using H

theorem sample : Win 20 32 (7,14) (12,13) (7,7) :=
  gate_win (c:=12) (r:=13) (t:=5) (by decide) (by decide)

theorem straight_remaining {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → 2 ≤ x → ¬SixEntry n c r i x y →
      AlignedHandoff.Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      ¬AlignedHandoff.Paid n c r t i x y → ¬AlignedHandoff.FourEntry c r n i x y →
      ¬(i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ NarrowHandoff.Covered n c r) →
      ¬(i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ CornerFringe.Extra n c r) →
      ¬EdgePaid c r t i x y → (5 ≤ (r:ℤ)-y → 3 ≤ x ∧ 3 ≤ y) →
      ¬(Region n c r i x y ∧ price r i x y ≤ 2*c+r-t) →
      (∀ u, Direct n c r i x y u → (2*c+r-t:ℕ) < directPrice r i x y u) →
      (∀ u, Direct n c r i x y u → ¬Joint i ((r:ℤ)+1) x y u (2*c+r-t)) →
      ¬Covered n c r t i x y →
      ¬(i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ 2 ≤ t ∧ x+1 ≤ t+y ∧ x+y+4<n ∧ y ≤ t+2) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply CopyClock.straight_remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep region oldbill joint
  by_cases done : Covered n c r t i x y
  · exact win top done
  · by_cases gate : i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ 2 ≤ t ∧ x+1 ≤ t+y ∧ x+y+4<n ∧ y ≤ t+2
    · exact gate_win top gate
    · exact finish t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep region oldbill joint done gate

#print axioms straight_remaining
#print axioms seal_third
#print axioms before_seal
#print axioms gate_win
#print axioms interval
#print axioms sample
#print axioms old_bill_fails
#print axioms switch_down
#print axioms first_turn
#print axioms reachable_wedge
end OMA.S_oeis_a225551.EarlySupport
