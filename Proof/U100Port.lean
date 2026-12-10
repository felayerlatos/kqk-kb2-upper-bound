import U100Early
import U100Corner
import U100Dock4
import U100Dock5
import U100Edges

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper98 SolUpper99
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false

def stripe100 (s : ℕ) (x y : ℤ) : Prop :=
  (x=4 ∨ x=5) ∧ x-1≤y ∧ y≤(s:ℤ)-1

private theorem dock4_100 {n : ℕ} : westDockSpec100 n 4 :=
  fun _a _i _y fit ix iy => westDock4_100 fit ix iy

private theorem dock5_100 {n : ℕ} : westDockSpec100 n 5 :=
  fun _a _i _y fit ix iy => westDock5_100 fit ix iy

theorem stripeWin100 {n : ℕ} {s : ℕ} {x y : ℤ} (big : 14≤s) (room : 2*s+3≤n)
    (reach : stripe100 s x y) :
    Win n (2*s-1) ((s:ℤ),(s:ℤ)+1) ((s:ℤ)+4,s) (x,y) := by
  obtain ⟨alt,low,high⟩ := reach
  rcases alt with rfl|rfl
  · have p := westStripeIf100 (s:=(s:ℤ)) (d:=4) (y:=y) (n:=n)
      (by omega) (by omega) ⟨low,high⟩ dock4_100 (westCorner4_100 (by omega))
    convert p using 1 <;> omega
  · have p := westStripeIf100 (s:=(s:ℤ)) (d:=5) (y:=y) (n:=n)
      (by omega) (by omega) ⟨low,high⟩ dock5_100 (westCorner5_100 (by omega))
    convert p using 1 <;> omega

theorem earlyStripeWin100 {n : ℕ} {s : ℕ} {x y : ℤ} (big : 14≤s) (room : 2*s+3≤n)
    (reach : stripe100 s x y) :
    Win n (2*s) ((s:ℤ),(s:ℤ)+2) ((s:ℤ)+4,s) (x,y) := by
  obtain ⟨alt,low,high⟩ := reach
  rcases alt with rfl|rfl
  · have p := earlyWestStripeIf100 (s:=(s:ℤ)) (d:=4) (y:=y) (n:=n)
      (by omega) (by omega) ⟨low,high⟩ dock4_100 (westCorner4_100 (by omega))
    convert p using 1 <;> omega
  · have p := earlyWestStripeIf100 (s:=(s:ℤ)) (d:=5) (y:=y) (n:=n)
      (by omega) (by omega) ⟨low,high⟩ dock5_100 (westCorner5_100 (by omega))
    convert p using 1 <;> omega

theorem heldWestStripe100 {t : ℕ} {x y : ℤ} (big : 16≤t) (reach : stripe100 (t-2) x y) :
    Win (board98 t) (2*t-5) (((t-2:ℕ):ℤ),((t-1:ℕ):ℤ)) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  have p := stripeWin100 (n:=board98 t) (s:=t-2) (by omega) (by simp [board98];omega) reach
  convert p using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem earlierWestStripe100 {t : ℕ} {x y : ℤ} (big : 16≤t) (reach : stripe100 (t-2) x y) :
    Win (board98 t) (2*t-4) (((t-2:ℕ):ℤ),(t:ℤ)) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  have p := earlyStripeWin100 (n:=board98 t) (s:=t-2) (by omega) (by simp [board98];omega) reach
  convert p using 1 <;> (try simp [Prod.ext_iff]) <;> omega

def clockBox100 (n j : ℕ) (x y : ℤ) : Prop :=
  Win n (2*j-1) ((j:ℤ),(j:ℤ)+1) ((j:ℤ)+4,j) (x,y)

/-- The common check is now conditional only on the interior base and
rim not already discharged by the West stripe. Neither the earlier
selected history nor the six first Black replies are inferred here. -/
theorem commonSeatViaRim100 {t : ℕ} (big : 16≤t)
    (base : ∀ x y, sw100 (board98 t) 18 14 x y → 0<x → 0<y → ¬stripe100 14 x y →
      clockBox100 (board98 t) 14 x y)
    (rim : ∀ j : ℕ, 14<j → j≤t-2 → ∀ x y, sw100 (board98 t) ((j:ℤ)+4) j x y →
       0<x → 0<y → (x=(j:ℤ)+3 ∨ y=(j:ℤ)-1) → ¬stripe100 j x y →
       clockBox100 (board98 t) j x y) :
    Win (board98 t) (3*t-9) (4,4) (at98 t (2,1)) (at98 t (0,0)) := by
  apply commonSeatWinHeldIf99 big
  intro x y lo hi lowy hiy diag
  have seed : ∀ f g, sw100 (board98 t) 18 14 f g → 0<f → 0<g →
      clockBox100 (board98 t) 14 f g := by
    intro f g h fpos gpos
    by_cases good : stripe100 14 f g
    · exact stripeWin100 (by omega : 14≤(14:ℕ)) (by simp [board98];omega) good
    · exact base f g h fpos gpos good
  have tips : ∀ j : ℕ, 14<j → j≤t-2 → ∀ f g, sw100 (board98 t) ((j:ℤ)+4) j f g →
      0<f → 0<g → (f=(j:ℤ)+3 ∨ g=(j:ℤ)-1) → clockBox100 (board98 t) j f g := by
    intro j hj bound f g h fpos gpos loc
    by_cases good : stripe100 j f g
    · exact stripeWin100 (by omega) (by simp [board98];omega) good
    · exact rim j hj bound f g h fpos gpos loc good
  have start : sw100 (board98 t) (((t-2:ℕ):ℤ)+4) (t-2:ℕ) x y := by
    simp [sw100,OnBoard,board98]
    omega
  have result := shrinkUntilEdgeOrRim100 (base:=14) (height:=t-2)
    (by decide) (by omega) (by simp [board98];omega) seed tips x y start (Or.inl ⟨by omega,by omega⟩)
  convert result using 1 <;> (try simp [Prod.ext_iff]) <;> omega

#print axioms heldWestStripe100
#print axioms earlierWestStripe100
#print axioms commonSeatViaRim100
end OMA.S_oeis_a225551.SolUpper100

