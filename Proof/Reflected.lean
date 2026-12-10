import EarlySupport

namespace OMA.S_oeis_a225551.Reflected
open StraightTurn TimedHandoff KnightRun DeepArrival InteriorCopy CopyClock AlignedHandoff
open EdgeBridge (After)
open private copy_step from InteriorCopy
open private swapWhite from RunLib

theorem flip {n k : ℕ} {i j C R f g : ℤ} (H : Win n k (i,j) (C,R) (f,g)) :
    Win n k (i,(n:ℤ)-1-j) (C,(n:ℤ)-1-R) (f,(n:ℤ)-1-g) :=
  swapWin (FileMirror.rotateWin (swapWin H))

private theorem plant_strip {n : ℕ} {i j d f g : ℤ} {q : Sq}
    (king : 4 ≤ i ∧ i < n ∧ 4 ≤ j ∧ j < n)
    (space : 3 ≤ d ∧ d+4 < n) (inside : 0 ≤ f ∧ f < d ∧ 0 ≤ g ∧ g < 3 ∧ (f+2 ≤ d ∨ g ≤ 1))
    (mv : WMove n (i,j) q (f,g) (i,j) (d,3)) :
    Win n ((clock i j d).toNat+7+1) (i,j) q (f,g) := by
  have spec := fun a b => @enter_cut n d 3 i j f g a b (by omega) (by omega) (by omega) (by omega)
  obtain ⟨a,b,can⟩ := cut_live (c:=d) (r:=3) (x:=f) (y:=g) (by omega) (by decide) (by omega)
  refine ⟨_,_,mv,Or.inr ⟨(a,b),(spec a b).2 can⟩,?_⟩
  rintro ⟨a,b⟩ bm
  obtain ⟨_,p⟩ := (spec a b).1 bm
  exact ⟨by unfold Cell at p;simp [Prod.ext_iff];omega,strip_clock space king p⟩

/-- Increase a queen coordinate while both kings stay off its travel segment. -/
private theorem raise {n : ℕ} {i h C R D f g : ℤ}
    (bounds : 0 ≤ C ∧ C < n ∧ R < D ∧ D < n ∧ 0 ≤ D)
    (clear : (i≠C ∨ h < R ∨ D < h) ∧ f≠C) :
    WMove n (i,h) (C,R) (f,g) (i,h) (C,D) := by
  right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,?_⟩
  exact ⟨(0,1),by decide,(D-R).toNat,by omega,by simp [Prod.ext_iff];omega,
    by intro k lo hi;simp [Prod.ext_iff];omega⟩

private theorem ceiling {n : ℕ} {i j C f : ℤ}
    (king : 5 ≤ j ∧ j < i ∧ i+7 < n) (box : 4 ≤ C ∧ C ≤ i+1)
    (side : f=C-1 ∨ f=C-2) : Win n ((i+5).toNat) (i,j) (C,5) (f,2) := by
  let d := if f=C-1 then C+2 else C
  have alt : (f=C-1 ∧ d=C+2) ∨ (f=C-2 ∧ d=C) := by dsimp [d];split <;> omega
  have mv : WMove n (i,j) (C,5) (f,2) (i,j) (d,3) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
    rcases alt with ⟨_,D⟩|⟨_,D⟩
    · exact ⟨(1,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
        by intro l lo hi;simp [Prod.ext_iff];omega⟩
    · exact ⟨(0,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
        by intro l lo hi;simp [Prod.ext_iff];omega⟩
  exact liftBudget (plant_strip (by omega) (by omega) (by omega) mv) (by unfold clock;omega)

def Options (C R f g : ℤ) := (f=C-2 ∧ g=R-1) ∨ ((f=C-1 ∨ f=C-2) ∧ g=R-3)

/-- In front of the queen, the king may remove children. The active rays to
the eight possible destinations stop above it. -/
private theorem children {n : ℕ} {i j C R f g : ℤ} (safe : C < i ∨ j ≤ R-4)
    (bm : BMove n (i,j) (C,R) (C-1,R-2) (f,g)) : Options C R f g := by
  rcases safe with east|below
  · exact ((replies (Or.inl east) : BMove n (i,j) (C,R) (C-1,R-2) (f,g) ↔ _).1 bm).2
  obtain ⟨_,adj,_,_,esc⟩ := bm
  simp [KAdj,Prod.ext_iff,abs_le] at adj
  have no := esc.resolve_left (by simp [Prod.ext_iff];omega)
  have file : f≠C := by
    rintro rfl
    apply no
    exact ⟨(0,-1),by decide,(R-g).toNat,by omega,by simp [Prod.ext_iff];omega,
      by intro l lo hi;simp [Prod.ext_iff];omega⟩
  have diag : C-f≠R-g := by
    intro d
    apply no
    exact ⟨(-1,-1),by decide,(R-g).toNat,by omega,by simp [Prod.ext_iff];omega,
      by intro l lo hi;simp [Prod.ext_iff];omega⟩
  unfold Options;omega

private theorem copy {n : ℕ} {i j C R f g : ℤ} (on : OnBoard n (f+1,g+2))
    (safe : f+1 < i ∨ j ≤ g-2) (opt : Options C R f g) :
    WMove n (i,j) (C,R) (f,g) (i,j) (f+1,g+2) := by
  right;refine ⟨rfl,on,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
  rcases opt with ⟨rfl,rfl⟩|⟨eq,rfl⟩
  · exact ⟨(-1,1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l lo hi;omega⟩
  · rcases eq with rfl|rfl
    · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l lo hi;omega⟩
    · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l lo hi;omega⟩

/-- Normalized ranks run down from the physical top edge. -/
theorem corridor {n : ℕ} {i j : ℤ} (king : 5 ≤ j ∧ j < i ∧ i+7 < n ∧ 12 ≤ i+j ∧ 4 ≤ (n:ℤ)-1-j)
    (k : ℕ) (C R : ℤ) (box : 3 ≤ C ∧ C ≤ i+1 ∧ 5 ≤ R ∧ R < n)
    (safe : C < i ∨ j ≤ R-4) (cash : i+2*C+R-8 ≤ k) :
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
  have H := corridor king (k-1) (f+1) (g+2) (by omega) (by omega) (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

/-- Before the first straight south step, both remaining black replies pay by
decreasing the file. A payable NW may instead spend its tempo on the king. -/
theorem choose_side {n : ℕ} {i h : ℤ}
    (king : 5 ≤ (n:ℤ)-1-h ∧ (n:ℤ)-1-h < i ∧ i+7 < n ∧ 12 ≤ i+((n:ℤ)-1-h) ∧ 4 ≤ i ∧ i < h)
    (k : ℕ) (C R : ℤ)
    (box : 3 ≤ C ∧ C ≤ i+1 ∧ 5 ≤ R ∧ C+R+1 < n ∧ C+R ≤ i+h-2)
    (cash : h+C+3 ≤ k ∧ (n:ℤ)+i+2*C-R-3 ≤ k) :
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
    have H := corridor (n:=n) (i:=i) (j:=j) (by dsimp [j];omega) (k-1) C D
      (by dsimp [D];omega) (by dsimp [j,D];omega) (by dsimp [D];omega)
    have north : Win n ((k-1)+1) (i,j) (C,E) (C-1,D-2) := ⟨_,_,mv,H⟩
    convert flip north using 1 <;> ((try simp [j,D,E,Prod.ext_iff]) <;> omega)
  have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
  have dec : k-1 < k := by omega
  have H := choose_side king (k-1) (f+1) (g+2) (by omega) (by omega)
  rw [show k=(k-1)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (k-1) _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

def Covers (n c r t : ℕ) (i x y : ℤ) : Prop :=
  let h := (r:ℤ)+1
  let j := (n:ℤ)-1-h
  i=x ∧ (c:ℤ)=x+t ∧ (r:ℤ)=y+t+1 ∧ 4 ≤ x ∧ 3 ≤ y ∧ 3 ≤ t ∧
  x+1 ≤ t+y ∧ x+y+4 < n ∧ 5 ≤ j ∧ j < x ∧ x+7 < n ∧ 12 ≤ x+j ∧
  (n:ℤ)+x ≤ 2*y+2*t+3

theorem handoff {n c r t : ℕ} {i x y : ℤ} (cov : Covers n c r t i x y) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨same,col,row,hx,hy,ht,time,span,top,west,room,both,price⟩ := cov
  subst i
  let k := 2*c+r-t-1
  rw [show 2*c+r-t=k+1 by dsimp [k];omega]
  have mv : WMove n (x,(r:ℤ)+1) (c,r) (x,y) (x,(r:ℤ)+1) (x+1,y+2) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,-1),by decide,t-1,by omega,by simp [Prod.ext_iff];omega,
      by intro l lo hi;simp [Prod.ext_iff];omega⟩
  refine ⟨_,_,mv,?_⟩
  change After n k _ _ (x,y)
  have H := choose_side (n:=n) (i:=x) (h:=(r:ℤ)+1) (by omega) k (x+1) (y+2)
    (by omega) (by dsimp [k];omega)
  simpa only [add_sub_cancel_right] using H

theorem sample : Win 21 35 (8,15) (13,14) (8,8) :=
  handoff (c:=13) (r:=14) (t:=5) (by unfold Covers;decide)

/-- On the near-minimum board every p admits a growing interval of exact
diagonal, delayed first arrivals previously outside all the last-round prices. -/
theorem diagonal {p t : ℕ} (size : 8 ≤ p) (time : p+2 ≤ 2*t ∧ t+3 ≤ p) :
    let n := 2*p+5
    let c := p+t
    let r := p+t+1
    Chase n c r t ((p:ℤ),(r:ℤ)+1) (p,p) ∧
    Win n (2*c+r-t) ((p:ℤ),(r:ℤ)+1) (c,r) (p,p) ∧
    ¬EarlySupport.Covered n c r t p p p ∧ ¬((p:ℤ) ≤ t+2) ∧
    ¬Pays (p:ℤ) ((p:ℤ)+t+2) ((p:ℤ)+1) ((p:ℤ)+2) (2*c+r-t) := by
  dsimp only
  have rel := turn (c:=p+t) (r:=p+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=2*p+5) (by omega) (by omega) (by omega) (by omega) rel
  refine ⟨?_,handoff (by unfold Covers;omega),by unfold EarlySupport.Covered;omega,by omega,
    EarlySupport.old_bill_fails (by omega) (by omega)⟩
  convert path using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega

/-- A band with independent file offset, elapsed time, and board size.
Both earlier sufficient conditions fail throughout it. -/
theorem near_diagonal {n x y t : ℕ} (coords : 8 ≤ y ∧ y ≤ x)
    (early : t+3 ≤ y ∧ x+t < 2*y)
    (width : x+y+4 < n ∧ n+x ≤ 2*y+2*t+3) :
    let c := x+t
    let r := y+t+1
    Chase n c r t ((x:ℤ),(r:ℤ)+1) (x,y) ∧
    Win n (2*c+r-t) ((x:ℤ),(r:ℤ)+1) (c,r) (x,y) ∧
    ¬EarlySupport.Covered n c r t x x y ∧ ¬((y:ℤ) ≤ t+2) ∧
    ¬Pays (x:ℤ) ((y:ℤ)+t+2) ((x:ℤ)+1) ((y:ℤ)+2) (2*c+r-t) := by
  dsimp only
  have rel := turn (c:=x+t) (r:=y+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) (by omega) rel
  refine ⟨?_,handoff (by unfold Covers;omega),by unfold EarlySupport.Covered;omega,by omega,
    EarlySupport.old_bill_fails (by omega) (by omega)⟩
  convert path using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega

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
      ¬Covers n c r t i x y →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply EarlySupport.straight_remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep region oldbill joint old gate
  by_cases reflected : Covers n c r t i x y
  · exact handoff reflected
  · exact finish t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep region oldbill joint old gate reflected

#print axioms corridor
#print axioms choose_side
#print axioms handoff
#print axioms sample
#print axioms diagonal
#print axioms near_diagonal
#print axioms straight_remaining

end OMA.S_oeis_a225551.Reflected
