import DeepArrival
namespace OMA.S_oeis_a225551.InteriorCopy
open StraightTurn TimedHandoff KnightRun DeepArrival AlignedHandoff
open EdgeBridge (After)
open private low_finish from Side
open private swapWhite from RunLib

private theorem strip {n M : ℕ} {i h c x y : ℤ} (room : M < n)
    (king : 4 ≤ i ∧ i ≤ M ∧ 4 ≤ h ∧ h ≤ M) (wall : 3 ≤ c ∧ c+4 < n ∧ c ≤ i+h)
    (p : Cell c 3 x y) : Win n (M+6) (i,h) (c,3) (x,y) := by
  have endgame (j f g : ℤ) (wi : 0 ≤ j) (_ : j < n) (lag : |j-f| ≤ 1) (cell : Cell c 3 f g) :=
    low_finish (n:=n) (by omega) (by omega) wi lag cell
  have H := follow_two_sides (n:=n) (c:=c) (r:=3) (by omega) (by omega) endgame (M-1) i h x y
    (by omega) (by omega) p (by omega) (by simp only [abs_le];omega)
  convert H using 1;omega

private theorem edge {n M : ℕ} {i h c r x y : ℤ} (room : M < n)
    (king : 4 ≤ i ∧ i ≤ M ∧ 4 ≤ h ∧ h ≤ M) (wall : 3 ≤ c ∧ c+4 < n ∧ 3 ≤ r ∧ r+4 < n ∧ c+r < i+h)
    (p : Cell c r x y) (cut : c=3 ∨ r=3) : Win n (M+6) (i,h) (c,r) (x,y) := by
  rcases cut with rfl|rfl
  · have sw : Cell r 3 y x := by unfold Cell at *;omega
    simpa using swapWin (strip (i:=h) (h:=i) room (by omega) (by omega) sw)
  · exact strip room king (by omega) p

private theorem copy_step {n : ℕ} {i h c r f g : ℤ}
    (on : OnBoard n (f+1,g+2)) (rearward : i > f+1 ∨ h > g+2)
    (opt : (f=c-2 ∧ g=r-1) ∨ ((f=c-1 ∨ f=c-2) ∧ g=r-3)) :
    WMove n (i,h) (c,r) (f,g) (i,h) (f+1,g+2) := by
  right;refine ⟨rfl,on,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
  rcases opt with ⟨rfl,rfl⟩|⟨eq,rfl⟩
  · exact ⟨(-1,1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j lo hi;omega⟩
  · rcases eq with rfl|rfl
    · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j lo hi;omega⟩
    · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j lo hi;omega⟩

/-- Black to move with NE knight displacement (1,2). Copy its actual step
with the queen; 2c+r falls on every reply and c+r never increases. -/
theorem relay {n M : ℕ} {i h : ℤ} (room : M < n)
    (king : 4 ≤ i ∧ i ≤ M ∧ 4 ≤ h ∧ h ≤ M)
    (k : ℕ) (c r : ℤ) (walls : 3 ≤ c ∧ 3 ≤ r ∧ c+r < i+h ∧ c+r+1 < n)
    (fuel : 2*c+r-11 ≤ k) :
    After n (k+(M+6)) (i,h) (c,r) (c-1,r-2) := by
  have rearward : rear (i,h) c r := by unfold rear;dsimp;omega
  have spec := fun a b => @replies n (i,h) c r a b rearward
  have live := (spec (c-1) (r-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨on,opt⟩ := (spec f g).1 bm
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  have cell : Cell c r f g := by unfold Cell;simp [OnBoard] at on;omega
  by_cases cut : c=3 ∨ r=3
  · exact liftBudget (edge room (by omega) (by omega) cell cut) (by omega)
  have smaller : k-1 < k := by omega
  have H := relay room king (k-1) (f+1) (g+2) (by omega) (by omega)
  have move := copy_step (n:=n) (i:=i) (h:=h) (c:=c) (r:=r) (f:=f) (g:=g)
    (by simp [OnBoard];omega) (by omega) opt
  have bank : (k-1+(M+6))+1 = k+(M+6) := by omega
  rw [←bank]
  refine ⟨_,_,move,?_⟩
  change After n _ _ _ (f,g)
  simpa only [add_sub_cancel_right] using H
termination_by k

/-- A vertical slide after the first black response. -/
private theorem lower {n : ℕ} {i h c r f g v : ℤ} (bounds : 0 ≤ c ∧ c < n ∧ 0 ≤ v ∧ v < r ∧ r < h ∧ h < n ∧ f < c) :
    WMove n (i,h) (c,r) (f,g) (i,h) (c,v) := by
  right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
    by simp [Prod.ext_iff];omega,?_⟩
  exact ⟨(0,-1),by decide,(r-v).toNat,by omega,by simp [Prod.ext_iff];omega,
    by intro j lo hi;simp [Prod.ext_iff];omega⟩

private theorem mounted {n M k : ℕ} {i h c r : ℤ} {q₀ b : Sq} (room : M < n)
    (king : 4 ≤ i ∧ i ≤ M ∧ 4 ≤ h ∧ h ≤ M)
    (walls : 3 ≤ c ∧ 3 ≤ r ∧ c+r < i+h ∧ c+r+1 < n) (fuel : 2*c+r-11 ≤ k)
    (shape : b=(c-1,r-2)) (move : WMove n (i,h) q₀ b (i,h) (c,r)) :
    Win n ((k+(M+6))+1) (i,h) q₀ b := by
  subst b
  exact ⟨_,_,move,relay room king k c r walls fuel⟩

/-- A sufficient geometric region, independent of the chase but using its exact remaining bank. -/
def Region (n c r : ℕ) (i x y : ℤ) :=
  4 ≤ i ∧ i < n ∧ 3 ≤ x ∧ 3 ≤ y ∧ x+2 ≤ c ∧ y+4 ≤ r ∧
    x+y+4 < i+((r:ℤ)+1) ∧ x+y+5 < n

def price (r : ℕ) (i x y : ℤ) : ℕ := (max i ((r:ℤ)+1)+x+y+max x y+2).toNat

theorem interior_win {n c r : ℕ} {i x y : ℤ}
    (room : c+4 < n) (top : r+4 < n) (region : Region n c r i x y) :
    Win n (price r i x y) (i,(r:ℤ)+1) (c,r) (x,y) := by
  unfold Region at region
  let M := max i.toNat (r+1)
  let k := (x+y+max x y-6).toNat
  have hm : (M:ℤ)=max i ((r:ℤ)+1) := by dsimp [M];omega
  have hk : (k:ℤ)=x+y+max x y-6 := by dsimp [k];omega
  have bank : price r i x y=(k+(M+6)+1)+1 := by unfold price;omega
  rw [bank]
  have first : WMove n (i,(r:ℤ)+1) (c,r) (x,y) (i,(r:ℤ)+1) (x+1,r) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,0),by decide,((c:ℤ)-(x+1)).toNat,by omega,by simp [Prod.ext_iff];omega,
      by intro j lo hi;simp [Prod.ext_iff];omega⟩
  have spec := fun a b => @enter_cut n (x+1) (r:ℤ) i ((r:ℤ)+1) x y a b
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨a,b,can⟩ := cut_live (c:=x+1) (r:=(r:ℤ)) (x:=x) (y:=y) (by omega) (by omega) (by omega)
  refine ⟨_,_,first,Or.inr ⟨(a,b),(spec a b).2 can⟩,?_⟩
  rintro ⟨f,g⟩ reply
  obtain ⟨adj,cell⟩ := (spec f g).1 reply
  unfold Cell at cell
  simp [KAdj,Prod.ext_iff,abs_le] at adj
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases same : f=x
  · have move := lower (n:=n) (i:=i) (h:=(r:ℤ)+1) (c:=x+1) (r:=(r:ℤ)) (f:=f) (g:=g) (v:=g+2) (by omega)
    exact mounted (M:=M) (by omega) (by omega) (by omega) (by omega)
      (by simp [Prod.ext_iff];omega) move
  · have move := lower (n:=n) (i:=i) (h:=(r:ℤ)+1) (c:=x+1) (r:=(r:ℤ)) (f:=f) (g:=g) (v:=g+1) (by omega)
    have H := mounted (n:=n) (M:=M) (k:=k) (i:=(r:ℤ)+1) (h:=i) (c:=g+1) (r:=x+1)
      (q₀:=((r:ℤ),x+1)) (b:=(g,f)) (by omega) (by omega) (by omega) (by omega)
      (by simp [Prod.ext_iff];omega) (swapWhite move)
    simpa using swapWin H

/-- Old and new queen squares are on the same file or the same southwest diagonal. -/
def Direct (n c r : ℕ) (i x y u : ℤ) : Prop :=
  (u=1 ∨ u=2) ∧ 4 ≤ i ∧ i < n ∧ 3 ≤ x ∧ 3 ≤ y ∧ y+3-u < r ∧
  x+y+3 < i+((r:ℤ)+1) ∧ x+y+4 < n ∧
  ((c:ℤ)=x+u ∨ (c:ℤ)-(x+u)=(r:ℤ)-(y+3-u))

def directPrice (r : ℕ) (i x y u : ℤ) : ℕ :=
  (max i ((r:ℤ)+1) + (if u=1 then 2*x+y else x+2*y)).toNat

theorem direct_win {n c r : ℕ} {i x y u : ℤ} (top : r+1 < n) (shape : Direct n c r i x y u) :
    Win n (directPrice r i x y u) (i,(r:ℤ)+1) (c,r) (x,y) := by
  obtain ⟨kind,wi,on,bx,by',below,behind,space,line⟩ := shape
  let M := max i.toNat (r+1)
  have hm : (M:ℤ)=max i ((r:ℤ)+1) := by dsimp [M];omega
  have move : WMove n (i,(r:ℤ)+1) (c,r) (x,y) (i,(r:ℤ)+1) (x+u,y+3-u) := by
    rcases line with file|diag
    · rw [←file];exact lower (by omega)
    · right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,?_⟩
      exact ⟨(-1,-1),by decide,((c:ℤ)-(x+u)).toNat,by omega,by simp [Prod.ext_iff];omega,
        by intro j lo hi;simp [Prod.ext_iff];omega⟩
  rcases kind with rfl|rfl
  · let k := (2*x+y-7).toNat
    have hk : (k:ℤ)=2*x+y-7 := by dsimp [k];omega
    have priceEq : directPrice r i x y 1=k+(M+6)+1 := by simp [directPrice];omega
    rw [priceEq]
    exact mounted (M:=M) (by omega) (by omega) (by omega) (by omega) (by simp [Prod.ext_iff];omega) move
  · let k := (x+2*y-7).toNat
    have hk : (k:ℤ)=x+2*y-7 := by dsimp [k];omega
    have priceEq : directPrice r i x y 2=k+(M+6)+1 := by simp [directPrice];omega
    rw [priceEq]
    have H := mounted (n:=n) (M:=M) (k:=k) (i:=(r:ℤ)+1) (h:=i) (c:=y+3-2) (r:=x+2)
      (q₀:=((r:ℤ),(c:ℤ))) (b:=(y,x)) (by omega) (by omega) (by omega) (by omega)
      (by simp [Prod.ext_iff];omega) (swapWhite move)
    simpa using swapWin H

/-- A three-parameter set of first arrivals; both the physical rank and the
gap to the old queen can grow independently, including the former 9p witness. -/
theorem reachable_region {n x y t : ℕ} (low : 4 ≤ x ∧ 3 ≤ y ∧ y ≤ x)
    (time : x+1 ≤ t+y ∧ y+1 ≤ t) (room : x+t+4 < n) (top : y+t+1+4 < n) :
    Chase n (x+t) (y+t+1) t ((x:ℤ),(y:ℤ)+t+2) (x,y) ∧
    Win n (2*(x+t)+(y+t+1)-t) ((x:ℤ),(y:ℤ)+t+2) (x+t,y+t+1) (x,y) := by
  have rel := turn (c:=x+t) (r:=y+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=n) (by omega) (by omega) (by omega) (by omega) rel
  constructor
  · convert path using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega
  · have H := direct_win (c:=x+t) (r:=y+t+1) (i:=(x:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ)) (u:=1)
      (n:=n) (by omega) (by unfold Direct;omega)
    have pay : directPrice (y+t+1) x x y 1 ≤ 2*(x+t)+(y+t+1)-t := by simp [directPrice];omega
    convert liftBudget H pay using 1 <;> ((try simp [Prod.ext_iff]) <;> omega)

theorem former_witness {p : ℕ} (hp : 6 ≤ p) :
    Win (6*p+6) (8*p) (2*(p:ℤ),3*(p:ℤ)+1) (4*(p:ℤ),3*(p:ℤ)) (2*(p:ℤ),(p:ℤ)-1) ∧
    8*p ≤ 9*p := by
  have H := direct_win (u:=1) (n:=6*p+6) (c:=4*p) (r:=3*p) (i:=2*(p:ℤ)) (x:=2*(p:ℤ)) (y:=(p:ℤ)-1)
    (by omega) (by unfold Direct;omega)
  refine ⟨?_,by omega⟩
  convert H using 1 <;> (simp [directPrice] <;> omega)

/-- The horizontal first move also covers reachable inputs with neither direct diagonal:
q=3p, d=2p+1, so the old queen is not already on either mounting line. -/
theorem horizontal_witness {p : ℕ} (hp : 6 ≤ p) :
    Chase (6*p+6) (5*p) (3*p) (3*p) (2*(p:ℤ),3*(p:ℤ)+1) (2*(p:ℤ),(p:ℤ)-1) ∧
    Win (6*p+6) (8*p+2) (2*(p:ℤ),3*(p:ℤ)+1) (5*(p:ℤ),3*(p:ℤ)) (2*(p:ℤ),(p:ℤ)-1) ∧
    8*p+2 ≤ 10*p ∧ ∀ u, ¬Direct (6*p+6) (5*p) (3*p) (2*(p:ℤ)) (2*(p:ℤ)) ((p:ℤ)-1) u := by
  have rel := turn (c:=5*p) (r:=3*p) p (2*p-1) (by omega) (by omega) (by omega)
  have path := relative_chase (n:=6*p+6) (by omega) (by omega) (by omega) (by omega) rel
  have H := interior_win (n:=6*p+6) (c:=5*p) (r:=3*p) (i:=2*(p:ℤ)) (x:=2*(p:ℤ)) (y:=(p:ℤ)-1)
    (by omega) (by omega) (by unfold Region;omega)
  refine ⟨?_,?_,by omega,?_⟩
  · convert path using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega
  · convert H using 1 <;> (simp [price] <;> omega)
  · intro u;unfold Direct;omega

/-- A real first arrival just outside the direct sufficient budget. -/
theorem one_short {p : ℕ} (hp : 6 ≤ p) :
    Chase (2*p+6) (2*p) (2*p+1) p ((p:ℤ),2*(p:ℤ)+2) (p,p) ∧
    Direct (2*p+6) (2*p) (2*p+1) (p:ℤ) p p 1 ∧
    ¬Direct (2*p+6) (2*p) (2*p+1) (p:ℤ) p p 2 ∧
    directPrice (2*p+1) (p:ℤ) p p 1 = 5*p+2 ∧ price (2*p+1) (p:ℤ) p p = 5*p+4 ∧
    2*(2*p)+(2*p+1)-p=5*p+1 := by
  have rel := turn (c:=2*p) (r:=2*p+1) 0 (p-1) (by omega) (by omega) (by decide)
  have path := relative_chase (n:=2*p+6) (by omega) (by omega) (by omega) (by omega) rel
  refine ⟨?_,by unfold Direct;omega,by unfold Direct;omega,by simp [directPrice];omega,
    by unfold price;omega,by omega⟩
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
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply DeepArrival.straight_remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep
  by_cases done : Region n c r i x y ∧ price r i x y ≤ 2*c+r-t
  · exact liftBudget (interior_win room top done.1) done.2
  · by_cases ready : ∃ u, Direct n c r i x y u ∧ directPrice r i x y u ≤ 2*c+r-t
    · obtain ⟨u,shape,fuel⟩ := ready
      exact liftBudget (direct_win (by omega) shape) fuel
    · apply finish t i x y clock early wi on lag p side six rel late paid wide cover extra edge deep done
      intro u shape
      by_contra! h
      exact ready ⟨u,shape,h⟩

#print axioms relay
#print axioms interior_win
#print axioms direct_win
#print axioms reachable_region
#print axioms former_witness
#print axioms horizontal_witness
#print axioms one_short
#print axioms straight_remaining

end OMA.S_oeis_a225551.InteriorCopy
