import PocketApproach
import PocketChecked
namespace OMA.S_oeis_a225551.SouthSupport
open KnightRun StraightTurn DeepArrival EastSwitch
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

private theorem sizes {c r : ℤ} (s : Shape c r) : 2≤c ∧ c≤4 ∧ 5≤r ∧ r≤9 := by
  unfold Shape at s;omega

private theorem transCell {c r f g : ℤ} : Cell c r f g ↔ Cell r c g f := by
  unfold Cell;omega

private theorem transEnd {n : ℕ} {c r : ℤ} (big : 12<n) (sh : Shape c r)
    (g f : ℤ) (cell : Cell r c g f) :
    Win n (2*c+1).toNat (2,c+3) (r,c) (g,f) :=
  swapWin (pocket big sh (transCell.mpr cell))

/-- Physical coordinates. Every safe cell behind the east and south lines is included. -/
theorem paid {n : ℕ} {a x r f g : ℤ}
    (big : 12<n) (sh : Shape ((n:ℤ)-1-x) r)
    (reach : 0≤a ∧ a<n ∧ |a-2|≤x-a-3)
    (cell : Cell ((n:ℤ)-1-x) r ((n:ℤ)-1-f) g) :
    Win n ((n:ℤ)-3-x+((n:ℤ)-1-a)).toNat (a,a) (x,r) (f,g) := by
  let c:ℤ:=(n:ℤ)-1-x
  let h:ℤ:=(n:ℤ)-1-a
  have geo:=sizes sh
  have dist : h-(c+3)=x-a-3 := by dsimp [h,c];omega
  have run:=approach (n:=n) (c:=c) (r:=r) (d:=c+3) (by dsimp [c];omega)
    (transEnd big sh) (x-a-3).toNat a h g ((n:ℤ)-1-f)
    (by dsimp [c,h];simp only [abs_le] at *;omega) (transCell.mp cell)
  have result:=FileMirror.rotateWin (swapWin run)
  change Win n _ ((n:ℤ)-1-h,a) ((n:ℤ)-1-c,r) ((n:ℤ)-1-((n:ℤ)-1-f),g) at result
  have steps : 0 ≤ x-a-3 := le_trans (abs_nonneg _) reach.2.2
  have len : (x-a-3).toNat+(2*c+1).toNat=((n:ℤ)-3-x+((n:ℤ)-1-a)).toNat := by dsimp [c];omega
  rw [len] at result
  simpa [h,c] using result

/-- Width, height and king-arrival tests required by this (sufficient) policy. -/
def Covered (n : ℕ) (a x r : ℤ) := 12<n ∧ Shape ((n:ℤ)-1-x) r ∧ 0≤a ∧ a<n ∧ |a-2|≤x-a-3

theorem allRays {n : ℕ} {a x r : ℤ} (cov : Covered n a x r) {z : Sq} (hz : Rays x r z) :
    Win n ((n:ℤ)-3-x+((n:ℤ)-1-a)).toNat (a,a) (x,r) z := by
  obtain ⟨big,sh,w⟩:=cov
  have sz:=sizes sh
  rcases hz with rfl|rfl|rfl <;> exact paid big sh w (by unfold Cell;omega)

/-- Remove solved southern nodes from the callback consumed by the existing full reply tree. -/
def Residual (n : ℕ) (a X R G : ℤ) : Prop := ∀ e d : ℕ, d≤e → X+e+2<n →
  let x:=X+e
  let r:=R+e-2*d-G
  ¬ Covered n a x r → Win n ((n:ℤ)-3-x+((n:ℤ)-1-a)).toNat (a,a) (x,r) (x+1,r-3)

theorem toStop {n : ℕ} {a X R G : ℤ} (rest : Residual n a X R G) : Stop n a X R G := by
  intro e d ed room
  dsimp only
  by_cases done : Covered n a (X+e) (R+e-2*d-G)
  · exact allRays done (Or.inr (Or.inr rfl))
  · exact rest e d ed room done

theorem reducedSwitch {n : ℕ} {t e a : ℤ} (J : ℕ) (face : Face n t e)
    (space : 2 ≤ a ∧ a+2 ≤ t ∧ t+2*J+2<n ∧ 2*(a+J)+2 ≤ n ∧ e ≤ J)
    (side : ∀ j : ℕ, j<J → Side n (Bank t e a (j+1)) (a+j) (t+2*j) (t+1))
    (rest : Residual n (a+J) (t+2*J) (t+1) ((J:ℤ)-e)) :
    Win n (2*n-3-n/2-(a+1).toNat) (a,a) (t+2,t+1) (t+1,t-1) :=
  switch J face space side (toStop rest)

#print axioms paid
#print axioms allRays
#print axioms reducedSwitch
end OMA.S_oeis_a225551.SouthSupport