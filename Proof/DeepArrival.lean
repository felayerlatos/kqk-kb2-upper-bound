import FringeResult
import Side
import FileMirror

namespace OMA.S_oeis_a225551.DeepArrival
open AlignedHandoff StraightTurn TimedHandoff KnightRun
open private low_finish walk from Side

/-- The black king travels west, then southwest, always maintaining a two-file lag. -/
theorem west {c r : ℕ} (a : ℕ) (wc : a+2 ≤ c) (hr : 1 ≤ r) :
    Relative c r a 2 ((a:ℤ)+2) 1 := by
  induction a with
  | zero => simpa using (Relative.start (c:=c) (r:=r))
  | succ a ih =>
    apply Relative.move (ih (by omega)) <;> (simp [Step,Inside] <;> omega)

theorem slant {c r : ℕ} (a b : ℕ) (wc : a+b+2 ≤ c) (hr : b+1 ≤ r) :
    Relative c r (a+b) 2 ((a:ℤ)+b+2) ((b:ℤ)+1) := by
  induction b with
  | zero => simpa using west (c:=c) (r:=r) a (by omega) (by omega)
  | succ b ih =>
    apply Relative.move (ih (by omega) (by omega)) <;> (simp [Step,Inside] <;> omega)

/-- One southeast reply crosses or avoids the queen diagonal and ends the horizontal chase. -/
theorem turn {c r : ℕ} (a b : ℕ) (wc : a+b+2 ≤ c) (hr : b+2 ≤ r) (skip : a≠1) :
    Relative c r (a+b+1) 0 ((a:ℤ)+b+1) ((b:ℤ)+2) := by
  apply Relative.move (slant a b wc (by omega)) <;> (simp [Step,Inside] <;> omega)

/-- First arrival on any of the three bottom ranks, with unbounded file and delay. -/
theorem bottom_route {p j n : ℕ} (hp : 4 ≤ p) (row : j ≤ 2) (room : 3*p+3 < n) :
    Chase n (3*p) (2*p+j+1) (2*p) ((p:ℤ),2*(p:ℤ)+j+2) ((p:ℤ),j) := by
  have rel := turn (c:=3*p) (r:=2*p+j+1) 0 (2*p-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) room rel
  convert path using 1 <;> simp [high,Prod.ext_iff] <;> omega

/-- First arrival on the third physical file, with both vertical distances unbounded. -/
theorem west_route {p n : ℕ} (hp : 4 ≤ p) (room : 2*p+6 < n) :
    Chase n (2*p+3) (2*p+3) (2*p+1) (2,2*(p:ℤ)+4) (2,(p:ℤ)+1) := by
  have rel := turn (c:=2*p+3) (r:=2*p+3) p p (by omega) (by omega) (by omega)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) room rel
  convert path using 1 <;> simp [high,Prod.ext_iff] <;> omega

theorem enter_cut {n : ℕ} {c r i h x y f g : ℤ} (hc : c < n) (hr : r < n)
    (high : r < h) (cell : 0 ≤ x ∧ x < c ∧ 0 ≤ y ∧ y < r ∧ (x+2 ≤ c ∨ y+2 ≤ r)) :
    BMove n (i,h) (c,r) (x,y) (f,g) ↔ KAdj (x,y) (f,g) ∧ Cell c r f g := by
  unfold Cell at *
  constructor
  · rintro ⟨on,k,_,_,hit⟩
    have step := k
    simp [KAdj,Prod.ext_iff,abs_le] at step
    have safe := hit.resolve_left (by simp [Prod.ext_iff];omega)
    have back : rear (i,h) c r := Or.inr high
    have fx : f≠c := by
      rintro rfl; exact safe (southFile back (by omega))
    have gy : g≠r := by
      rintro rfl; apply safe
      refine ⟨(-1,0),by decide,(c-f).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
      intro l _ _;simp [Prod.ext_iff];omega
    have dg : c-f≠r-g := fun eq => safe (southDiag back (by omega) eq)
    simp [OnBoard] at on
    exact ⟨k,by omega⟩
  · rintro ⟨k,cg⟩
    refine ⟨by simp [OnBoard];omega,k,by simp [Prod.ext_iff];omega,
      by simp [KAdj,Prod.ext_iff,abs_le];omega,Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

/-- Even from a checked square there is a reply inside a rectangle at least 3 by 3. -/
theorem cut_live {c r x y : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (p : 0 ≤ x ∧ x < c ∧ 0 ≤ y ∧ y < r) :
    ∃ f g, KAdj (x,y) (f,g) ∧ Cell c r f g := by
  let f := if x=0 then 1 else x-1
  let g := if y=0 then 1 else y-1
  have hf : 0 ≤ f ∧ f<c ∧ f≠x ∧ |x-f|≤1 := by dsimp [f];split_ifs <;> simp only [abs_le] <;> omega
  have hg : 0 ≤ g ∧ g<r ∧ g≠y ∧ |y-g|≤1 := by dsimp [g];split_ifs <;> simp only [abs_le] <;> omega
  by_cases diag : c-f=r-y
  · exact ⟨f,g,by simp [KAdj,Prod.ext_iff,abs_le] at *; omega,by unfold Cell;omega⟩
  · exact ⟨f,y,by simp [KAdj,Prod.ext_iff,abs_le] at *; omega,by unfold Cell;omega⟩

theorem third_file {n c r : ℕ} {i y : ℤ} (hc : 4 ≤ c) (hr : 3 ≤ r)
    (room : c+4 < n) (top : r+4 < n) (p : Cell c r 2 y) (lag : |i-2|≤1)
    (safe : y+2 ≤ r) :
    Win n ((4-i).toNat+(r+7)+1) (i,(r:ℤ)+1) (c,r) (2,y) := by
  have bounds := p
  unfold Cell at bounds
  rw [abs_le] at lag
  have move : WMove n (i,(r:ℤ)+1) (c,r) (2,y) (i,(r:ℤ)+1) (3,r) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,0),by decide,c-3,by omega,by simp [Prod.ext_iff];omega,
      by intro l _ _;simp [Prod.ext_iff];omega⟩
  have spec := fun f g => @enter_cut n 3 (r:ℤ) i ((r:ℤ)+1) 2 y f g (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨f,g,can⟩ := cut_live (c:=3) (r:=(r:ℤ)) (x:=2) (y:=y) (by omega) (by omega) (by omega)
  refine ⟨_,_,move,Or.inr ⟨(f,g),(spec f g).2 can⟩,?_⟩
  rintro ⟨a,b⟩ reply
  obtain ⟨_,next⟩ := (spec a b).1 reply
  exact ⟨by unfold Cell at next;simp [Prod.ext_iff];omega,
    walk hr top (by omega) (4-i).toNat i a b (by omega) next⟩

theorem follow_two_sides {n tail : ℕ} {c r : ℤ} (cw : 3 ≤ c ∧ c < n) (rh : 3 ≤ r ∧ r+1 < n)
    (finish : ∀ (i x y : ℤ), 0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y →
      Win n tail (i,r+1) (c,r) (x,y)) (k : ℕ) (i h x y : ℤ)
    (wi : 0 ≤ i ∧ i < n) (wh : r+1 ≤ h ∧ h < n) (p : Cell c r x y)
    (vertical : h-(r+1) ≤ k) (horizontal : |i-x| ≤ 1 ∨ (x < i ∧ i ≤ (k:ℤ)+1) ∨ (i < x ∧ c-2-i ≤ k)) :
    Win n (k+tail) (i,h) (c,r) (x,y) := by
  induction k generalizing i h x y with
  | zero =>
    have he : h=r+1 := by omega
    subst h
    apply liftBudget (finish i x y wi.1 wi.2 _ p) (by omega)
    unfold Cell at p;rw [abs_le] at *;omega
  | succ k ih =>
    by_cases ready : |i-x| ≤ 1 ∧ h=r+1
    · obtain ⟨hx,rfl⟩ := ready
      exact liftBudget (finish i x y wi.1 wi.2 hx p) (by omega)
    let I := if x+1 < i then i-1 else if i+1 < x then i+1 else x
    let H := max (r+1) (h-1)
    have cp := p
    unfold Cell at cp
    have ii : 0 ≤ I ∧ I < n ∧ |I-i| ≤ 1 := by
      dsimp [I];split_ifs <;> simp only [abs_le] <;> omega
    have hh : r+1 ≤ H ∧ H < n ∧ |H-h| ≤ 1 ∧ H-(r+1) ≤ k := by simp only [H,abs_le];omega
    have moved : (i,h)≠(I,H) := by
      intro eq
      have ex := congrArg Prod.fst eq
      have ey := congrArg Prod.snd eq
      dsimp only at ex ey
      dsimp [I] at ex
      dsimp [H] at ey
      simp only [abs_le] at ready
      split_ifs at ex <;> omega
    have leg : WMove n (i,h) (c,r) (x,y) (I,H) (c,r) := by
      left;refine ⟨rfl,by simp [OnBoard];omega,?_,by simp [Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
      exact ⟨moved,by rw [abs_sub_comm];exact ii.2.2,by rw [abs_sub_comm];exact hh.2.2.1⟩
    have spec := fun f g => @cage_move n c r I H x y f g cw.2 (by omega) (by omega) p
    obtain ⟨f,g,lg⟩ := cage_live cw.1 rh.1 p
    rw [Nat.succ_add]
    refine ⟨_,_,leg,Or.inr ⟨(f,g),(spec f g).2 lg⟩,?_⟩
    rintro ⟨a,b⟩ bm
    obtain ⟨adj,next⟩ := (spec a b).1 bm
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    refine ⟨by unfold Cell at next;simp [Prod.ext_iff];omega, ih I H a b ⟨ii.1,ii.2.1⟩
      ⟨hh.1,hh.2.1⟩ next hh.2.2.2 ?_⟩
    dsimp [I];split_ifs <;> simp_all only [abs_le] <;> omega

/-- Maximum horizontal debt, conditional on which way the one-file lag points.
The black reply to the queen cut can enlarge that lag by at most one. -/
def cutClock (c r : ℕ) (i x : ℤ) : ℕ :=
  max (r-3) (if x < i then (i-1).toNat else if i < x then ((c:ℤ)-2-i).toNat else 0)

private theorem after_floor {n c r : ℕ} {i x y : ℤ} (hc : 3 ≤ c) (hr : 4 ≤ r)
    (room : c+4 < n) (top : r+1 < n) (ceiling : 7 < n)
    (wi : 0 ≤ i ∧ i < n) (lag : |i-x|≤1)
    (bounds : 0 ≤ x ∧ x < c ∧ 0 ≤ y ∧ y ≤ 2 ∧ (x+2 ≤ c ∨ y ≤ 1)) :
    EdgeBridge.After n (cutClock c r i x + 7) (i,(r:ℤ)+1) (c,3) (x,y) := by
  have spec := fun f g => @enter_cut n (c:ℤ) 3 i ((r:ℤ)+1) x y f g (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨f,g,can⟩ := cut_live (c:=(c:ℤ)) (r:=3) (x:=x) (y:=y) (by omega) (by omega) (by omega)
  refine ⟨Or.inr ⟨(f,g),(spec f g).2 can⟩,?_⟩
  rintro ⟨a,b⟩ reply
  obtain ⟨adj,next⟩ := (spec a b).1 reply
  refine ⟨by unfold Cell at next;simp [Prod.ext_iff];omega,?_⟩
  have endgame (j f g : ℤ) (wj : 0 ≤ j) (_ : j < n) (near : |j-f| ≤ 1) (cell : Cell c 3 f g) :=
    low_finish (by omega) ceiling wj near cell
  apply follow_two_sides (by omega) (by omega) endgame _ _ _ _ _ wi (by omega) next
  · unfold cutClock;omega
  · simp [KAdj,Prod.ext_iff,abs_le] at adj
    rw [abs_le] at lag
    unfold cutClock
    split_ifs <;> simp only [abs_le] <;> omega

theorem bottom_three {n c r : ℕ} {i x y : ℤ} (hc : 3 ≤ c) (hr : 4 ≤ r)
    (room : c+4 < n) (top : r+1 < n) (ceiling : 7 < n)
    (wi : 0 ≤ i ∧ i < n) (lag : |i-x|≤1) (p : Cell c r x y)
    (row : y ≤ 2) (safe : x+2 ≤ c ∨ y ≤ 1) :
    Win n (cutClock c r i x + 7 + 1) (i,(r:ℤ)+1) (c,r) (x,y) := by
  have bounds := p
  unfold Cell at bounds
  have move : WMove n (i,(r:ℤ)+1) (c,r) (x,y) (i,(r:ℤ)+1) (c,3) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
      by simp [Prod.ext_iff];omega,?_⟩
    exact ⟨(0,-1),by decide,r-3,by omega,by simp [Prod.ext_iff];omega,
      by intro l _ _;simp [Prod.ext_iff];omega⟩
  exact ⟨_,_,move,after_floor hc hr room top ceiling wi lag (by omega)⟩

/-- Descend the southeast diagonal to rank three. Only the *new* queen file bounds the strip. -/
theorem diagonal_floor {n old c r : ℕ} {i x y : ℤ} (line : c+3=old+r)
    (hc : 3 ≤ c) (hr : 4 ≤ r) (room : c+4 < n) (top : r+1 < n) (ceiling : 7 < n)
    (wi : 0 ≤ i ∧ i < n) (lag : |i-x|≤1) (bounds : 0 ≤ x ∧ x+2 ≤ c ∧ 0 ≤ y ∧ y ≤ 2) :
    Win n (cutClock c r i x + 7 + 1) (i,(r:ℤ)+1) (old,r) (x,y) := by
  have move : WMove n (i,(r:ℤ)+1) (old,r) (x,y) (i,(r:ℤ)+1) (c,3) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
      by simp [Prod.ext_iff];omega,?_⟩
    exact ⟨(1,-1),by decide,r-3,by omega,by simp [Prod.ext_iff];omega,
      by intro l _ _;simp [Prod.ext_iff];omega⟩
  exact ⟨_,_,move,after_floor hc hr room top ceiling wi lag (by omega)⟩

/-- At the queen-capture exception the prefix forces on-time arrival and pays for the
diagonal appropriate to the actual right edge. -/
theorem diagonal_rescue {n c r t : ℕ} {i x : ℤ} (hc : 11 ≤ c) (hr : 7 ≤ r)
    (room : c+4 < n) (top : r+4 < n) (last : x=(c:ℤ)-1) (lag : |i-x|≤1)
    (early : (c:ℤ)+2-r ≤ t)
    (late : (c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i)
    (rel : Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-2)) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,2) := by
  have inv := invariants (by omega) (by omega) rel
  have exactTime : (t:ℤ)=(c:ℤ)+2-r := by by_contra h;have := late (by omega);omega
  have near := abs_le.mp lag
  by_cases east : c+r+1 < n
  · have H := diagonal_floor (n:=n) (old:=c) (c:=c+r-3) (r:=r) (i:=i) (x:=x) (y:=2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) lag (by omega)
    apply liftBudget H
    unfold cutClock;split_ifs <;> omega
  · let a := n-1-c
    let v := a+r-3
    let I : ℤ := (n:ℤ)-1-i
    let X : ℤ := (n:ℤ)-1-x
    have H := diagonal_floor (n:=n) (old:=a) (c:=v) (r:=r) (i:=I) (x:=X) (y:=2)
      (by dsimp [v];omega) (by dsimp [v];omega) (by omega) (by dsimp [v,a];omega)
      (by omega) (by omega) (by dsimp [I];omega) (by dsimp [I,X];rw [abs_le];omega)
      (by dsimp [v,a,X];omega)
    have pay : cutClock v r I X+7+1 ≤ 2*c+r-t := by
      unfold cutClock;dsimp [I,X,v,a];split_ifs <;> omega
    convert FileMirror.rotateWin (liftBudget H pay) using 1 <;>
      (simp [FileMirror.rot,Prod.ext_iff,I,X,a] <;> omega)

/-- Physical side strips whose exact clock fits this particular arrival. -/
def EdgePaid (c r t : ℕ) (i x y : ℤ) : Prop :=
  (x=2 ∧ y+2≤r ∧ (4-i).toNat+(r+7)+1 ≤ 2*c+r-t) ∨
  (4≤r ∧ y≤2 ∧ (x+2≤c ∨ y≤1) ∧ cutClock c r i x+8 ≤ 2*c+r-t)

theorem edge_paid {n c r t : ℕ} {i x y : ℤ} (hc : 11 ≤ c) (hr : 3 ≤ r)
    (room : c+4 < n) (top : r+4 < n) (wi : 0 ≤ i ∧ i < n) (lag : |i-x|≤1)
    (p : Cell c r x y) (covered : EdgePaid c r t i x y) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  rcases covered with ⟨rfl,safe,time⟩ | ⟨rh,row,safe,time⟩
  · exact liftBudget (third_file (by omega) hr room top p lag safe) time
  · exact liftBudget (bottom_three (by omega) rh room (by omega) (by omega) wi lag p row safe) (by omega)

theorem third_paid {c r t : ℕ} {i y : ℤ} (hc : 11≤c) (clock : t≤c-1) (lag : |i-2|≤1)
    (depth : y+2≤r) : EdgePaid c r t i 2 y := by
  left;rw [abs_le] at lag;exact ⟨rfl,depth,by omega⟩

theorem bottom_paid {c r t : ℕ} {i x y : ℤ} (hc : 11≤c) (hr : 6≤r) (clock : t≤c-1)
    (p : Cell c r x y) (lag : |i-x|≤1) (row : y≤2) (safe : x+2≤c ∨ y≤1) :
    EdgePaid c r t i x y := by
  right;refine ⟨by omega,row,safe,?_⟩
  unfold Cell at p
  rw [abs_le] at lag
  unfold cutClock
  split_ifs <;> omega

/-- The whole bottom band of deep arrivals under the exact prefix clock. -/
theorem deep_floor_win {n c r t : ℕ} {i x y : ℤ} (hc : 11 ≤ c)
    (room : c+4 < n) (top : r+4 < n)
    (early : (c:ℤ)+2-r ≤ t) (wi : 0 ≤ i ∧ i < n) (lag : |i-x|≤1)
    (p : Cell c r x y) (row : y ≤ 2) (depth : 5 ≤ (r:ℤ)-y)
    (late : (c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i)
    (rel : Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y)) :
    Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y) := by
  have bounds := p
  unfold Cell at bounds
  by_cases safe : x+2 ≤ c ∨ y ≤ 1
  · apply edge_paid hc (by omega) room top wi lag p
    right;refine ⟨by omega,row,safe,?_⟩
    have near := abs_le.mp lag
    by_cases onTime : (t:ℤ)=(c:ℤ)+2-r
    · unfold cutClock;split_ifs <;> omega
    · have := late (by omega)
      unfold cutClock;split_ifs <;> omega
  · obtain rfl : y=2 := by omega
    exact diagonal_rescue hc (by omega) room top (by omega) lag early late rel

/-- A legal interior continuation point for the reduced callback. -/
theorem interior_route {p n : ℕ} (hp : 6 ≤ p) (room : 4*p+3 < n) :
    Chase n (4*p) (3*p) (2*p) (2*(p:ℤ),3*(p:ℤ)+1) (2*(p:ℤ),(p:ℤ)-1) := by
  have rel := turn (c:=4*p) (r:=3*p) 0 (2*p-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) room rel
  convert path using 1 <;> simp [high,Prod.ext_iff] <;> omega

/-- After a single southeast reply the black king follows file c-1 south until the king arrives. -/
theorem last_file_route {n r : ℕ} (hr : 8 ≤ r) (room : (2*r-5)+3 < n) :
    Chase n (2*r-5) r (r-3) ((2*r:ℤ)-6,(r:ℤ)+1) ((2*r:ℤ)-6,2) := by
  let c := 2*r-5
  have rail (j : ℕ) (small : j+4 ≤ r) : Relative c r (j+1) 0 1 ((j:ℤ)+2) := by
    induction j with
    | zero => exact Relative.move Relative.start (by simp) (by unfold Step;decide) (by unfold Inside;dsimp [c];omega) (by decide)
    | succ j ih =>
      apply Relative.move (ih (by omega)) <;> simp [Step,Inside,c] <;> omega
  have rel := rail (r-4) (by omega)
  have path := relative_chase (n:=n) (c:=2*r-5) (r:=r) (by omega) (by omega) (by omega) room rel
  have castC : ((2*r-5:ℕ):ℤ)=2*(r:ℤ)-5 := by omega
  convert path using 1 <;> (try simp [high,Prod.ext_iff,castC]) <;> omega

theorem outside_old_paid {n c r t : ℕ} {i x y : ℤ} (depth : 5 ≤ (r:ℤ)-y) :
    ¬Paid n c r t i x y := by
  rintro ⟨j,hj,_,eq,_⟩
  have bound : (kind j).d ≤ 4 := by unfold nKinds at hj;interval_cases j <;> decide
  omega

theorem interior_outside {p n : ℕ} (hp : 6 ≤ p) :
    ¬EdgePaid (4*p) (3*p) (2*p) (2*(p:ℤ)) (2*(p:ℤ)) ((p:ℤ)-1) ∧
    ¬Paid n (4*p) (3*p) (2*p) (2*(p:ℤ)) (2*(p:ℤ)) ((p:ℤ)-1) ∧
    ¬SixEntry n (4*p) (3*p) (2*(p:ℤ)) (2*(p:ℤ)) ((p:ℤ)-1) ∧
    ¬FourEntry (4*p) (3*p) n (2*(p:ℤ)) (2*(p:ℤ)) ((p:ℤ)-1) := by
  refine ⟨by unfold EdgePaid;omega,outside_old_paid (by omega),by unfold SixEntry;omega,
    by unfold FourEntry;omega⟩

theorem initial_legal {n c r : ℕ} (hc : 3 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1) (room : c+3 < n) :
    Start n ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro h; have := KnightRun.rayShape h; omega) | (simp [OnBoard,KAdj,Prod.ext_iff] <;> omega)

/-- A real reply above the proposed rank-three seal at the interior witness. -/
theorem interior_escape {p n : ℕ} (hp : 6 ≤ p) (room : 4*p+3 < n) :
    WMove n (2*(p:ℤ),3*(p:ℤ)+1) (4*(p:ℤ),3*(p:ℤ)) (2*(p:ℤ),(p:ℤ)-1)
      (2*(p:ℤ),3*(p:ℤ)+1) (4*(p:ℤ),3) ∧
    BMove n (2*(p:ℤ),3*(p:ℤ)+1) (4*(p:ℤ),3) (2*(p:ℤ),(p:ℤ)-1) (2*(p:ℤ),(p:ℤ)) := by
  constructor
  · right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
      by simp [Prod.ext_iff];omega,?_⟩
    exact ⟨(0,-1),by decide,3*p-3,by omega,by simp [Prod.ext_iff];omega,
      by intro l _ _;simp [Prod.ext_iff];omega⟩
  · refine ⟨by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],
      by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,Or.inr ?_⟩
    intro h;have := rayShape h;omega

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
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply CornerFringe.remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide cover extra
  by_cases inBand : EdgePaid c r t i x y
  · exact edge_paid hc hr room top ⟨wi,on⟩ lag p inBand
  · by_cases floorBand : y ≤ 2 ∧ 5 ≤ (r:ℤ)-y
    · exact deep_floor_win hc room top early ⟨wi,on⟩ lag p floorBand.1 floorBand.2 late rel
    · apply finish t i x y clock early wi on lag p side six rel late paid wide cover extra inBand
      intro deep
      have notTwo : x≠2 := by
        rintro rfl
        exact inBand (third_paid hc clock lag (by omega))
      omega

#print axioms bottom_route
#print axioms west_route
#print axioms third_file
#print axioms deep_floor_win
#print axioms interior_escape
#print axioms interior_outside
#print axioms initial_legal
#print axioms interior_route
#print axioms last_file_route
#print axioms bottom_three
#print axioms straight_remaining
end OMA.S_oeis_a225551.DeepArrival
