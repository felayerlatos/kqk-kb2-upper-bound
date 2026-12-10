import Reflected
import Pocket
namespace OMA.S_oeis_a225551.Delayed
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open StraightTurn TimedHandoff KnightRun DeepArrival InteriorCopy CopyClock AlignedHandoff
open EdgeBridge (After)
open private copy_step from InteriorCopy
open private swapWhite swapBlack from RunLib
open private children copy ceiling raise plant_strip from Reflected
open Reflected (Options flip)

private theorem escort {n : ℕ} {C R : ℤ} (space : 16 < n)
    (box : 4 ≤ C ∧ 5 ≤ R ∧ 16 ≤ 2*C+R ∧ 2*C+R ≤ 18)
    (k : ℕ) (i j f g : ℤ) (board : C+1 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n)
    (dist : i-(C+1) ≤ k ∧ |j-C| ≤ k) (cell : Cell C R f g) :
    Win n (k+(3*C+R-10).toNat) (i,j) (C,R) (f,g) := by
  have span : C ≤ 6 ∧ R ≤ 10 := by omega
  by_cases home : i=C+1 ∧ j=C
  · obtain ⟨rfl,rfl⟩ := home
    exact liftBudget (pocket space box cell) (by omega)
  cases k with
  | zero => simp [abs_le] at dist;omega
  | succ k =>
    let I := max (C+1) (i-1)
    let J := max (j-1) (min (j+1) C)
    have sep := cell;unfold Cell at sep
    have mv : WMove n (i,j) (C,R) (f,g) (I,J) (C,R) := by
      left;refine ⟨rfl,by simp [OnBoard,I,J];omega,by simp [KAdj,Prod.ext_iff,abs_le,I,J];omega,
        by simp [Prod.ext_iff,I];omega,by simp [Prod.ext_iff,I];omega,by simp [KAdj,Prod.ext_iff,abs_le,I];omega⟩
    have rot : Cell R C g f := by unfold Cell at *;omega
    have spec := fun z v => @cage_move n R C J I g f v z (by omega) (by omega) (by dsimp [I];omega) rot
    obtain ⟨v,z,live⟩ := cage_live (by omega : 3 ≤ R) (by omega : 3 ≤ C) rot
    rw [show k+1+(3*C+R-10).toNat=(k+(3*C+R-10).toNat)+1 by omega]
    refine ⟨_,_,mv,Or.inr ⟨(z,v),swapBlack ((spec z v).2 live)⟩,?_⟩
    rintro ⟨a,b⟩ bm
    obtain ⟨_,next⟩ := (spec a b).1 (swapBlack bm)
    have p : Cell C R a b := by unfold Cell at *;omega
    exact ⟨by unfold Cell at p;simp [Prod.ext_iff];omega,
      escort space box k I J a b (by dsimp [I,J];omega)
        (by dsimp [I,J];simp only [abs_le] at *;omega) p⟩
termination_by k

theorem corridor3 {n : ℕ} {i j : ℤ} (king : 5 ≤ j ∧ j < i ∧ i+7 < n ∧ 15 ≤ i+j ∧ 4 ≤ (n:ℤ)-1-j ∧ 16 < n)
    (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ C ≤ i+1 ∧ 5 ≤ R ∧ R < n)
    (safe : C < i ∨ j ≤ R-4) (cash : 16 ≤ 2*C+R ∧ i+2*C+R-11 ≤ k) :
    After n k (i,j) (C,R) (C-1,R-2) := by
  have live : BMove n (i,j) (C,R) (C-1,R-2) (C-2,R-1) := by
    refine ⟨by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],
      by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,Or.inr ?_⟩
    intro hit;have := rayShape hit;omega
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  have opt := children safe bm
  have choice := opt
  unfold Options at choice
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases west : C=3
  · subst C
    by_cases room : R+4 < n
    · have p : Cell R 3 g f := by unfold Cell;omega
      have H := swapWin (strip_clock (n:=n) (i:=j) (h:=i) (by omega) (by omega) p)
      exact liftBudget H (by unfold clock;omega)
    · let s := (n:ℤ)-1-R
      let h := (n:ℤ)-1-j
      let v := (n:ℤ)-1-g
      have mv := raise (n:=n) (i:=i) (h:=h) (C:=3) (R:=s) (D:=s+5) (f:=f) (g:=v)
        (by dsimp [s];omega) (by omega)
      have sw := swapWhite mv
      have H := plant_strip (n:=n) (i:=h) (j:=i) (d:=s+5) (f:=v) (g:=f)
        (by dsimp [h];omega) (by dsimp [s];omega) (by dsimp [s,v];omega) sw
      have out := flip (swapWin H)
      apply liftBudget (w:= (i,j)) (q:=(3,R)) (b:=(f,g)) (by
        convert out using 1 <;> simp [s,h,v])
      unfold clock;dsimp [s,h];omega
  by_cases close : 2*C+R ≤ 18
  · have p : Cell C R f g := by unfold Cell;omega
    have d := escort (n:=n) (by omega) (by omega : 4 ≤ C ∧ 5 ≤ R ∧ 16 ≤ 2*C+R ∧ 2*C+R ≤ 18)
      (i-(C+1)).toNat i j f g (by omega) (by simp only [abs_le];omega) p
    exact liftBudget d (by omega)
  by_cases land : R=5 ∧ g=2
  · obtain ⟨rfl,rfl⟩ := land
    exact liftBudget (ceiling (by omega) (by omega) (by omega)) (by omega)
  by_cases opposite : R=(n:ℤ)-1 ∧ g=R-1
  · obtain ⟨rfl,rfl⟩ := opposite
    let h := (n:ℤ)-1-j
    have mv := raise (n:=n) (i:=i) (h:=h) (C:=C) (R:=0) (D:=3) (f:=f) (g:=1)
      (by omega) (by dsimp [h];omega)
    have H := flip (plant_strip (by dsimp [h];omega) (by omega) (by omega) mv)
    apply liftBudget (w:= (i,j)) (q:=(C,(n:ℤ)-1)) (b:=(f,(n:ℤ)-1-1)) (by
      convert H using 1 <;> simp [h])
    unfold clock;dsimp [h];omega
  have sep := bm.2.2.2.1
  simp [KAdj,Prod.ext_iff,abs_le] at sep
  have future : f+1 < i ∨ j ≤ g-2 := by omega
  have mv := copy (n:=n) (i:=i) (j:=j) (by simp [OnBoard];omega) future opt
  have dec : k-1 < k := by omega
  have H := corridor3 king (k-1) (f+1) (g+2) (by omega) (by omega) (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

theorem choose3 {n : ℕ} {i h : ℤ}
    (king : 5 ≤ (n:ℤ)-1-h ∧ (n:ℤ)-1-h < i ∧ i+7 < n ∧ 15 ≤ i+((n:ℤ)-1-h) ∧ 4 ≤ i ∧ i < h ∧ 16 < n)
    (k : ℕ) (C R : ℤ)
    (box : 3 ≤ C ∧ C ≤ i+1 ∧ 5 ≤ R ∧ C+R+1 < n ∧ C+R ≤ i+h-2)
    (cash : h+C+3 ≤ k ∧ (n:ℤ)+i+2*C-R-6 ≤ k) :
    After n k (i,h) (C,R) (C-1,R-2) := by
  have spec := fun a b => @replies n (i,h) C R a b (by unfold rear;dsimp;omega)
  have alive := (spec (C-1) (R-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
  refine ⟨Or.inr ⟨_,alive⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨on,opt⟩ := (spec f g).1 bm
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases west : C=3
  · subst C
    have p : Cell R 3 g f := by unfold Cell;omega
    have H := swapWin (strip_clock (n:=n) (i:=h) (h:=i) (by omega) (by omega) p)
    exact liftBudget H (by unfold clock;omega)
  by_cases land : R=5 ∧ g=2
  · obtain ⟨rfl,rfl⟩ := land
    exact liftBudget (EarlySupport.seal_third (by omega) (by omega) (by omega)) (by omega)
  by_cases support : f=C-2 ∧ g=R-1 ∧ h+2*R+C-7 ≤ k
  · obtain ⟨rfl,rfl,bill⟩ := support
    exact EarlySupport.switch_down (by omega) (by omega) bill
  by_cases straight : f=C-1
  · have rank : g=R-3 := by omega
    subst f;subst g
    let j := (n:ℤ)-1-h
    let D := (n:ℤ)+4-R
    let E := (n:ℤ)-1-R
    have mv := raise (n:=n) (i:=i) (h:=j) (C:=C) (R:=E) (D:=D) (f:=C-1) (g:=D-2)
      (by dsimp [D,E];omega) (by dsimp [D,E,j];omega)
    have dec : 0 < k := by omega
    have H := corridor3 (n:=n) (i:=i) (j:=j) (by dsimp [j];omega) (k-1) C D
      (by dsimp [D];omega) (by dsimp [j,D];omega) (by dsimp [D];omega)
    have north : Win n ((k-1)+1) (i,j) (C,E) (C-1,D-2) := ⟨_,_,mv,H⟩
    convert flip north using 1 <;> ((try simp [j,D,E,Prod.ext_iff]) <;> omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1 < k := by omega
  have H := choose3 king (k-1) (f+1) (g+2) (by omega) (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

theorem south2 {n : ℕ} {i h : ℤ} (bounds : 8 ≤ i ∧ i < h ∧ 6 ≤ h ∧ h < n)
    (space : 16 < n) (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ 5 ≤ R ∧ C ≤ i+1 ∧ C+R < i+h ∧ C+R+1 < n)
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
    exact liftBudget (EarlySupport.seal_third (by omega) (by omega) (by omega)) (by omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1 < k := by omega
  have H := south2 bounds space (k-1) (f+1) (g+2) (by omega)
    (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

def Priced (n c r t : ℕ) (i x y : ℤ) : Prop :=
  let h := (r:ℤ)+1
  let j := (n:ℤ)-1-h
  i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ 3 ≤ t ∧
  x+1 ≤ t+y ∧ x+y+4 < n ∧ 5 ≤ j ∧ j < x ∧ x+7 < n ∧ 15 ≤ x+j ∧ 16 < n ∧
  (n:ℤ)+x ≤ 2*y+2*t+6

theorem handoff {n c r t : ℕ} {i x y : ℤ} (cov : Priced n c r t i x y) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨same,col,row,hx,hy,ht,time,span,top,west,room,both,wide,price⟩ := cov
  subst i
  let k := 2*c+r-t-1
  rw [show 2*c+r-t=k+1 by dsimp [k];omega]
  have mv : WMove n (x,(r:ℤ)+1) (c,r) (x,y) (x,(r:ℤ)+1) (x+1,y+2) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,-1),by decide,t-1,by omega,by simp [Prod.ext_iff];omega,
      by intro l lo hi;simp [Prod.ext_iff];omega⟩
  refine ⟨_,_,mv,?_⟩
  change After n k _ _ (x,y)
  have H := choose3 (n:=n) (i:=x) (h:=(r:ℤ)+1) (by omega) k (x+1) (y+2)
    (by omega) (by dsimp [k];omega)
  simpa only [add_sub_cancel_right] using H

theorem gate_credit {n c r t : ℕ} {i x y : ℤ} (D : ℕ) (top : r+1 < n)
    (gate : i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 8 ≤ x ∧ 5 ≤ y ∧ 2 ≤ t ∧
      x+1 ≤ t+y ∧ x+y+4 < n ∧ y ≤ t+4+D) :
    Win n (2*c+r-t+D) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨eq,col,row,hx,hy,ht,time,span,bill⟩ := gate
  subst i
  let k := 2*c+r-t+D-1
  rw [show 2*c+r-t+D=k+1 by dsimp [k];omega]
  have mv : WMove n (x,(r:ℤ)+1) (c,r) (x,y) (x,(r:ℤ)+1) (x+1,y+2) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,-1),by decide,t-1,by omega,by simp [Prod.ext_iff];omega,
      by intro j lo hi;simp [Prod.ext_iff];omega⟩
  refine ⟨_,_,mv,?_⟩
  change After n k _ _ (x,y)
  have H := south2 (n:=n) (i:=x) (h:=(r:ℤ)+1) (by omega) (by omega) k (x+1) (y+2)
    (by omega) (by dsimp [k];omega)
  simpa only [add_sub_cancel_right] using H



/-- At t=1 the queen already occupies the mounting square. Spend the
first move bringing the king directly behind it. -/
theorem diag_credit {p t n D : ℕ} (size : 8 ≤ p) (time : 1 ≤ t ∧ p ≤ t+4+D)
    (space : 2*p+4 < n ∧ p+t+2 < n) :
    Win n (2*(p+t)+(p+t+1)-t+D) ((p:ℤ),(p:ℤ)+t+2)
      ((p:ℤ)+t,(p:ℤ)+t+1) ((p:ℤ),p) := by
  by_cases one : t=1
  · subst t
    let k:=2*(p+1)+(p+1+1)-1+D-1
    rw [show 2*(p+1)+(p+1+1)-1+D=k+1 by dsimp [k];omega]
    have step : WMove n ((p:ℤ),(p:ℤ)+1+2) ((p:ℤ)+1,(p:ℤ)+1+1) (p,p)
        ((p:ℤ)+1,(p:ℤ)+1+2) ((p:ℤ)+1,(p:ℤ)+1+1) := by
      left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    refine ⟨_,_,step,?_⟩
    change After n k _ _ _
    have H := south2 (n:=n) (i:=(p:ℤ)+1) (h:=(p:ℤ)+1+2) (by omega) (by omega)
      k ((p:ℤ)+1) ((p:ℤ)+1+1) (by omega) (by dsimp [k];omega)
    convert H using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply gate_credit (c:=p+t) (r:=p+t+1) (t:=t) D (by omega)
    omega

theorem sample36 : Win 23 36 (9,16) (14,15) (9,9) := by
  have mv : WMove 23 (9,16) (14,15) (9,9) (9,16) (10,11) := by
    have f : Fits 23 0 ⟨0,22,22,true⟩ := by unfold Fits;decide
    exact white_of (w:=(9,16)) (q:=(14,15)) (b:=(9,9)) (u:=(9,16)) (t:=(10,11)) f (by decide)
  exact ⟨_,_,mv,choose3 (n:=23) (i:=9) (h:=16) (by decide) 35 10 11 (by decide) (by decide)⟩

theorem sample : Win 23 38 (9,16) (14,15) (9,9) :=
  handoff (c:=14) (r:=15) (t:=5) (by unfold Priced;decide)

theorem diagonal3 {p t : ℕ} (sz : 9 ≤ p) (tm : 3 ≤ t ∧ p ≤ 2*t+1 ∧ t+3 ≤ p) :
    Win (2*p+5) (2*(p+t)+(p+t+1)-t) ((p:ℤ),(p:ℤ)+t+2) (p+t,p+t+1) (p,p) := by
  by_cases enough : 15 ≤ 2*(p:ℤ)-t+2
  · apply handoff (c:=p+t) (r:=p+t+1) (t:=t)
    unfold Priced;omega
  · apply Reflected.handoff (c:=p+t) (r:=p+t+1) (t:=t)
    unfold Reflected.Covers;omega

theorem tight {c r t : ℕ} {l q d : ℤ} (hc : 3 ≤ c) (hr : r=c+1)
    (rel : Relative c r t l q d) (depth : d=(t:ℤ)+1) :
    (l=2 ∧ q=(t:ℤ)+2) ∨ (0 < t ∧ l=0 ∧ q=(t:ℤ)) := by
  induction rel with
  | start => omega
  | @move t l q d L Q D prev guard adj cell file ih =>
    have inv := invariants hc (by omega) prev
    simp only [Step,abs_le] at adj
    have old := ih (by omega)
    unfold Inside at cell
    simp only [abs_le] at guard
    split at file <;> omega

/-- The maximal-depth slice of a single admissible transition. -/
theorem tight_step {c r t : ℕ} {l q d L Q D : ℤ} (hc : 3 ≤ c) (hr : r=c+1)
    (prev : Relative c r t l q d) (guard : ¬(|l| ≤ 1 ∧ (c:ℤ)+2-r ≤ t))
    (adj : Step q d Q D) (cell : Inside c r Q D)
    (file : L=(if 1 < l then l-1 else 0)+(Q-q)) (dep : D=(t:ℤ)+2) :
    d=(t:ℤ)+1 ∧ l=2 ∧ q=(t:ℤ)+2 ∧ ((Q=q+1 ∧ L=2) ∨ (Q=q-1 ∧ L=0)) := by
  have inv := invariants hc (by omega) prev
  simp only [Step,abs_le] at adj
  have old := tight hc hr prev (by omega)
  unfold Inside at cell
  simp only [abs_le] at guard
  split at file <;> omega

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
      ¬EarlySupport.Covered n c r t i x y →
      ¬(i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ 2 ≤ t ∧ x+1 ≤ t+y ∧ x+y+4<n ∧ y ≤ t+2) →
      ¬Reflected.Covers n c r t i x y →
      ¬Priced n c r t i x y →
      ¬(i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 8≤x ∧ 5≤y ∧ 2≤t ∧ x+1≤t+y ∧ x+y+4<n ∧ y≤t+4) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply Reflected.straight_remaining hc hr height room top
  intro t i x y clk e wi on lag cell side six rel late paid wide cover extra edge deep region bill joint old gate reflected
  by_cases mine : Priced n c r t i x y
  · exact handoff mine
  by_cases south : i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 8≤x ∧ 5≤y ∧ 2≤t ∧ x+1≤t+y ∧ x+y+4<n ∧ y≤t+4
  · simpa using gate_credit (n:=n) (c:=c) (r:=r) (t:=t) 0 (by omega) (by simpa using south)
  exact finish t i x y clk e wi on lag cell side six rel late paid wide cover extra edge deep region bill joint old gate reflected mine south

#print axioms sample36
#print axioms straight_remaining
#print axioms diagonal3
#print axioms gate_credit
#print axioms tight_step
end OMA.S_oeis_a225551.Delayed
