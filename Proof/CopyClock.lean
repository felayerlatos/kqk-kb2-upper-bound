import ShortTail

namespace OMA.S_oeis_a225551.CopyClock
open StraightTurn TimedHandoff KnightRun DeepArrival InteriorCopy AlignedHandoff
open EdgeBridge (After)
open private low_finish from Side
open private copy_step from InteriorCopy

private theorem chase_step {n k : ℕ} {c i h H x y : ℤ}
    (room : 3 ≤ c ∧ c+4 < n) (king : 1 ≤ i ∧ i < n ∧ 4 ≤ H ∧ H < n ∧ |H-h| ≤ 1)
    (p : Cell c 3 x y)
    (tail : ∀ f g, KAdj (x,y) (f,g) → Cell c 3 f g → Win n k (i-1,H) (c,3) (f,g)) :
    Win n (k+1) (i,h) (c,3) (x,y) := by
  have bounds := p
  unfold Cell at bounds
  have mv : WMove n (i,h) (c,3) (x,y) (i-1,H) (c,3) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le] at *;omega,
      by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
  have spec := fun f g => @cage_move n c 3 (i-1) H x y f g (by omega) (by omega) (by omega) p
  obtain ⟨a,b,live⟩ := cage_live room.1 (by decide) p
  refine ⟨_,_,mv,Or.inr ⟨(a,b),(spec a b).2 live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨adj,next⟩ := (spec f g).1 bm
  exact ⟨by unfold Cell at next;simp [Prod.ext_iff];omega,tail f g adj next⟩

private theorem at_two {n : ℕ} {c x y : ℤ} (room : 3 ≤ c ∧ c+4 < n)
    (p : Cell c 3 x y) (low : x ≤ 2) : Win n 6 (2,4) (c,3) (x,y) := by
  have bounds := p;unfold Cell at bounds
  have cases : x=0 ∨ x=1 ∨ x=2 := by omega
  rcases cases with rfl|rfl|rfl
  · apply chase_step (H:=4) room (by norm_num;omega) p
    intro f g adj next
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have b := next;unfold Cell at b
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl
    · exact plant_1_0 room.2 room.1 next
    · exact plant_1_1 room.2 room.1 next
  · exact plant_2_1 room.2 room.1 p
  · exact plant_2_2 room.2 room.1 p

private theorem last_left {n : ℕ} {c i x y : ℤ} (room : 3 ≤ c ∧ c+4 < n)
    (p : Cell c 3 x y) (far : x+1 < i ∧ i ≤ 3) : Win n 7 (i,4) (c,3) (x,y) := by
  have bounds := p;unfold Cell at bounds
  rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
  · exact liftBudget (at_two room p (by omega)) (by decide)
  · apply chase_step (H:=4) room (by norm_num;omega) p
    intro f g adj next
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    exact at_two room next (by omega)

private theorem left_chase {n : ℕ} {c : ℤ} (room : 3 ≤ c ∧ c+4 < n)
    (k : ℕ) (i h x y : ℤ) (board : 0 ≤ i ∧ i < n ∧ 4 ≤ h ∧ h < n)
    (p : Cell c 3 x y) (vertical : h-4 ≤ k) (ahead : x ≤ i+1) (debt : i ≤ (k:ℤ)+3) :
    Win n (k+7) (i,h) (c,3) (x,y) := by
  by_cases near : |i-x|≤1
  · exact follow_two_sides (c:=c) (r:=3) (by omega) (by omega)
      (fun _ _ _ wi _ lag cell => low_finish room.2 (by omega) wi lag cell)
      k i h x y (by omega) (by omega) p vertical (Or.inl near)
  have far : x+1 < i := by simp only [abs_le] at near;omega
  cases k with
  | zero =>
    have hh : h=4 := by omega
    subst h;exact last_left room p (by omega)
  | succ k =>
    have b := p;unfold Cell at b
    rw [Nat.succ_add]
    apply chase_step (H:=max 4 (h-1)) room (by simp only [abs_le];omega) p
    intro f g adj next
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    exact left_chase room k (i-1) (max 4 (h-1)) f g (by omega) next (by omega) (by omega) (by omega)
termination_by k

/-- Seven final white moves cover the three end-of-chase positions on the left
where horizontal alignment can still be two or three squares away. -/
def clock (i h wall : ℤ) : ℤ := max (h-4) (max (i-3) (wall-2-i))
theorem strip_clock {n : ℕ} {i h c x y : ℤ} (room : 3 ≤ c ∧ c+4 < n)
    (board : 4 ≤ i ∧ i < n ∧ 4 ≤ h ∧ h < n) (p : Cell c 3 x y) :
    Win n ((clock i h c).toNat+7) (i,h) (c,3) (x,y) := by
  let k := (clock i h c).toNat
  have kv : h-4 ≤ (k:ℤ) ∧ i ≤ (k:ℤ)+3 ∧ c-2-i ≤ (k:ℤ) := by dsimp [k,clock];omega
  by_cases left : x ≤ i+1
  · exact left_chase room k i h x y (by omega) p kv.1 left kv.2.1
  · exact follow_two_sides (c:=c) (r:=3) (by omega) (by omega)
      (fun _ _ _ wi _ lag cell => low_finish room.2 (by omega) wi lag cell)
      k i h x y (by omega) (by omega) p kv.1 (Or.inr (Or.inr (by omega)))

/-- Counts of northwest, south and southwest copies at the current queen square. -/
def Track (C R c r a b w : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ w ∧ c=C-a-w ∧ r=R+a-b-w ∧ 3 ≤ c ∧ 3 ≤ r ∧
    11 ≤ 2*c+r+2*w

theorem account {C R c r a b w : ℤ} (q : Track C R c r a b w) :
    a+b+w + 2*w + 2*c+r = 2*C+R := by unfold Track at q;omega

/-- One clock for each possible exit, including the spent southwest moves. At
(3,3) the policy chooses the bottom. B counts the mounting white move. -/
def Pays (i h C R : ℤ) (B : ℕ) : Prop :=
  ∀ c r a b w : ℤ, Track C R c r a b w → c=3 ∨ r=3 →
    (1+a+b+w+7 + (if r=3 then clock i h c else clock h i r)) ≤ B

private theorem joint_after {n B : ℕ} {i h C R : ℤ} (on : 4 ≤ i ∧ i < n ∧ 4 ≤ h ∧ h < n)
    (space : C+R < i+h ∧ C+R+1 < n) (pay : Pays i h C R B)
    (c r a b w : ℤ) (route : Track C R c r a b w) (fuel : ℕ)
    (ledger : (fuel:ℤ)+1+a+b+w=B) : After n fuel (i,h) (c,r) (c-1,r-2) := by
  have inv := route
  unfold Track at inv
  have rearward : rear (i,h) c r := by unfold rear;dsimp;omega
  have spec := fun f g => @replies n (i,h) c r f g rearward
  have live := (spec (c-1) (r-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨onB,opt⟩ := (spec f g).1 bm
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  have cell : Cell c r f g := by unfold Cell;simp [OnBoard] at onB;omega
  by_cases south : r=3
  · subst r
    have bill := pay c 3 a b w route (Or.inr rfl)
    simp only [if_true] at bill
    exact liftBudget (strip_clock (by omega) on cell) (by unfold clock at *;omega)
  by_cases west : c=3
  · subst c
    have bill := pay 3 r a b w route (Or.inl rfl)
    simp only [south,if_false] at bill
    have sw : Cell r 3 g f := by unfold Cell at *;omega
    have H := swapWin (strip_clock (n:=n) (i:=h) (h:=i) (by omega) (by omega) sw)
    have H0 : Win n ((clock h i r).toNat+7) (i,h) (3,r) (f,g) := by simpa using H
    apply liftBudget H0
    unfold clock at *;omega
  have next (A D W : ℤ) (track : Track C R (f+1) (g+2) A D W) (spent : A+D+W=a+b+w+1) :
      Win n fuel (i,h) (c,r) (f,g) := by
    have bound := track;unfold Track at bound
    have mv := copy_step (n:=n) (i:=i) (h:=h) (by simp [OnBoard];omega) (by omega) opt
    have positive : 0 < fuel := by
      -- Continue south to the third rank. This is a valid terminal bill even off the chosen branch.
      have endTrack : Track C R c 3 a (b+r-3) w := by unfold Track;omega
      have H := pay c 3 a (b+r-3) w endTrack (Or.inr rfl)
      simp [clock] at H
      omega
    have smaller : fuel-1 < fuel := by omega
    have H := joint_after on space pay (f+1) (g+2) A D W track (fuel-1) (by omega)
    rw [show fuel=(fuel-1)+1 by omega] at ⊢
    refine ⟨_,_,mv,?_⟩
    change After n (fuel-1) _ _ (f,g)
    simpa only [add_sub_cancel_right] using H
  rcases opt with e | ⟨e,down⟩
  · exact next (a+1) b w (by unfold Track;omega) (by omega)
  · rcases e with e|e
    · exact next a (b+1) w (by unfold Track;omega) (by omega)
    · exact next a b (w+1) (by unfold Track;omega) (by omega)
termination_by fuel

/-- All direct geometric entries have C,R ≥ 4. -/
theorem mounted_joint {n B : ℕ} {i h C R : ℤ} {old z : Sq}
    (on : 4 ≤ i ∧ i < n ∧ 4 ≤ h ∧ h < n)
    (start : 4 ≤ C ∧ 4 ≤ R ∧ C+R < i+h ∧ C+R+1 < n)
    (pay : Pays i h C R B) (shape : z=(C-1,R-2))
    (mv : WMove n (i,h) old z (i,h) (C,R)) : Win n B (i,h) old z := by
  subst z
  have first : Track C R C R 0 0 0 := by unfold Track;omega
  have terminal : Track C R C 3 0 (R-3) 0 := by unfold Track;omega
  have pos := pay C 3 0 (R-3) 0 terminal (Or.inr rfl)
  simp [clock] at pos
  have H := joint_after on (by omega) pay C R 0 0 0 first (B-1) (by omega)
  have P : 0 < B := by omega
  cases B with
  | zero => omega
  | succ k =>
    refine ⟨_,_,mv,?_⟩
    change After n k _ _ _
    simpa only [Nat.add_one_sub_one] using H

/-- Eliminate the exit variables analytically. All three components of the
actual pursuit clock fit below M-3, and an interior-to-edge copy leaves
2c+r+2w ≥ 11. -/
theorem uniform_pay {i h C R : ℤ} {B : ℕ}
    (space : C+R < i+h) (money : max i h + 2*C+R-6 ≤ B) : Pays i h C R B := by
  intro c r a b w tr cut
  have id := account tr
  unfold Track at tr
  unfold clock
  split_ifs <;> omega

open private lower from InteriorCopy
open private swapWhite from RunLib

def Joint (i h x y u : ℤ) (B : ℕ) : Prop :=
  if u=1 then Pays i h (x+1) (y+2) B else Pays h i (y+1) (x+2) B

theorem direct_joint {n c r B : ℕ} {i x y u : ℤ} (top : r+1 < n)
    (shape : Direct n c r i x y u) (paid : Joint i ((r:ℤ)+1) x y u B) :
    Win n B (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨kind,wi,on,bx,by',below,behind,space,line⟩ := shape
  have move : WMove n (i,(r:ℤ)+1) (c,r) (x,y) (i,(r:ℤ)+1) (x+u,y+3-u) := by
    rcases line with file|diag
    · rw [←file];exact lower (by omega)
    · right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,?_⟩
      exact ⟨(-1,-1),by decide,((c:ℤ)-(x+u)).toNat,by omega,by simp [Prod.ext_iff];omega,
        by intro j lo hi;simp [Prod.ext_iff];omega⟩
  rcases kind with rfl|rfl
  · apply mounted_joint (C:=x+1) (R:=y+2) (by omega) (by omega) (by simpa [Joint] using paid)
      (by simp) (by simpa only [show y+3-1=y+2 by omega] using move)
  · have H := mounted_joint (n:=n) (B:=B) (i:=(r:ℤ)+1) (h:=i) (C:=y+1) (R:=x+2)
      (old:=((r:ℤ),(c:ℤ))) (z:=(y,x)) (by omega) (by omega) (by simpa [Joint] using paid)
      (by simp)
      (by convert swapWhite move using 1 <;> (simp [Prod.ext_iff] <;> omega))
    simpa using swapWin H

theorem direct_two_less {n c r : ℕ} {i x y u : ℤ} (top : r+1 < n)
    (shape : Direct n c r i x y u) :
    Win n (directPrice r i x y u - 2) (i,(r:ℤ)+1) (c,r) (x,y) := by
  apply direct_joint top shape
  obtain ⟨kind,wi,on,bx,by',below,behind,space,line⟩ := shape
  rcases kind with rfl|rfl <;> simp [Joint] <;> apply uniform_pay
  all_goals first | omega | (simp [directPrice];omega)

theorem reachable_band {n x y t : ℕ} (low : 4 ≤ x ∧ 3 ≤ y ∧ y ≤ x)
    (time : x+1 ≤ t+y ∧ y ≤ t+1) (room : x+t+4 < n) (top : y+t+1+4 < n) (span : x+y+4 < n) :
    Chase n (x+t) (y+t+1) t ((x:ℤ),(y:ℤ)+t+2) (x,y) ∧
    Win n (2*(x+t)+(y+t+1)-t) ((x:ℤ),(y:ℤ)+t+2) (x+t,y+t+1) (x,y) := by
  have rel := turn (c:=x+t) (r:=y+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) (by omega) rel
  constructor
  · convert path using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega
  · have H := direct_two_less (c:=x+t) (r:=y+t+1) (i:=(x:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ)) (u:=1)
      (n:=n) (by omega) (by unfold Direct;omega)
    have pay : directPrice (y+t+1) x x y 1 - 2 ≤ 2*(x+t)+(y+t+1)-t := by simp [directPrice];omega
    convert liftBudget H pay using 1 <;> ((try simp [Prod.ext_iff]) <;> omega)

/-- Exact bills on the former one-short family. The exit rank and the number
of southwest moves are taken from the very same legal copy prefix. -/
theorem boundary_bills {p : ℕ} {c r a b w : ℤ} (hp : 6 ≤ p)
    (tr : Track ((p:ℤ)+1) ((p:ℤ)+2) c r a b w) :
    (r=3 → 1+a+b+w+7+clock p (2*(p:ℤ)+2) c = 5*(p:ℤ)+7-2*c-2*w ∧
      5*(p:ℤ)+7-2*c-2*w ≤ 5*(p:ℤ)-1) ∧
    (c=3 → 1+a+b+w+7+clock (2*(p:ℤ)+2) p r = 5*(p:ℤ)+5-r-2*w ∧
      5*(p:ℤ)+5-r-2*w ≤ 5*(p:ℤ)) := by
  have id := account tr
  unfold Track at tr
  unfold clock;omega

theorem boundary {n p : ℕ} (hp : 6 ≤ p) (room : 2*p+5 < n) :
    Win n (5*p) ((p:ℤ),2*(p:ℤ)+2) (2*(p:ℤ),2*(p:ℤ)+1) (p,p) := by
  have P : Pays (p:ℤ) (2*(p:ℤ)+2) ((p:ℤ)+1) ((p:ℤ)+2) (5*p) := by
    intro c r a b w tr cut
    obtain ⟨S,W⟩ := boundary_bills hp tr
    split_ifs with south
    · have := S south;omega
    · have := W (by omega);omega
  have H := direct_joint (n:=n) (B:=5*p) (r:=2*p+1) (c:=2*p) (i:=(p:ℤ))
    (x:=(p:ℤ)) (y:=(p:ℤ)) (u:=1) (by omega) (by unfold Direct;omega)
    (by simpa [Joint,Nat.cast_add,Nat.cast_mul,add_assoc] using P)
  convert H using 1 <;> ((try simp [Prod.ext_iff]) <;> omega)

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
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply InteriorCopy.straight_remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep region oldbill
  by_cases h : ∃ u, Direct n c r i x y u ∧ Joint i ((r:ℤ)+1) x y u (2*c+r-t)
  · obtain ⟨u,shape,fuel⟩ := h
    exact direct_joint (by omega) shape fuel
  · apply finish t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep region oldbill
    intro u shape fuel
    exact h ⟨u,shape,fuel⟩

#print axioms strip_clock
#print axioms mounted_joint
#print axioms direct_joint
#print axioms direct_two_less
#print axioms reachable_band
#print axioms boundary_bills
#print axioms boundary
#print axioms straight_remaining

end OMA.S_oeis_a225551.CopyClock
