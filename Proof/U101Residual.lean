import U101Right
import U101Middle
import U101West

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun SolUpper98 SolUpper99 SolUpper100
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def missingRim101 (s : ℕ) (x y : ℤ) : Prop :=
  (y=(s:ℤ)-1 ∧ 6≤x ∧ x≤(s:ℤ)-1) ∨
  (y=(s:ℤ)-1 ∧ x=(s:ℤ)+2) ∨
  (x=(s:ℤ)+3 ∧ 6≤y ∧ y≤(s:ℤ)-2)

local macro "closeGeo101" : tactic =>
  `(tactic| (simp [sw100,OnBoard,Prod.ext_iff] at * <;> omega))

/-- Complete induction with a fixed base and exactly the residual rim.
The two new middle slots use the same lower-height induction hypothesis
as the ordinary interior. Real contacts do not appear among the premises. -/
theorem reduceResidualRim101 {n s : ℕ} (big : 14≤s) (room : 2*s+3≤n)
    (seed : ∀ x y, sw100 n 18 14 x y → 0<x → 0<y → ¬stripe100 14 x y → clockBox100 n 14 x y)
    (rim : ∀ h : ℕ, 14<h → h≤s → ∀ x y, sw100 n ((h:ℤ)+4) h x y →
      missingRim101 h x y → clockBox100 n h x y) :
    ∀ x y, sw100 n ((s:ℤ)+4) s x y → (0<x ∧ 0<y ∨ 2*s+4≤n) → clockBox100 n s x y := by
  induction s with
  | zero => omega
  | succ j ih =>
    intro x y shape ready
    by_cases int : 0<x ∧ 0<y
    · by_cases same : j+1=14
      · by_cases hit : stripe100 14 x y
        · rw [same]
          exact stripeWin100 (by decide : 14≤(14:ℕ)) (by omega) hit
        · rw [same]
          exact seed x y (by have hh := shape;rw [same] at hh;closeGeo101) int.1 int.2 hit
      · have old (f g : ℤ) (inside : sw100 n (((j+1:ℕ):ℤ)+3) (((j+1:ℕ):ℤ)-1) f g) :
            Win n (2*j-1) (((j+1:ℕ):ℤ)-1,((j+1:ℕ):ℤ))
              (((j+1:ℕ):ℤ)+3,((j+1:ℕ):ℤ)-1) (f,g) := by
          have p := ih (by omega) (by omega) (fun v a b => rim v a (by omega))
            f g (by closeGeo101) (Or.inr (by omega))
          unfold clockBox100 at p
          convert p using 1 <;> (try simp [Prod.ext_iff]) <;> omega
        by_cases endRight : x=((j+1:ℕ):ℤ)+3
        · by_cases low : y≤5
          · rw [endRight]
            exact rightLowRim101 (by omega) room (by omega)
          · exact rim (j+1) (by omega) (by omega) x y shape
              (Or.inr (Or.inr ⟨endRight,by omega,by closeGeo101⟩))
        · by_cases endTop : y=((j+1:ℕ):ℤ)-1
          · by_cases west : x≤5
            · rw [endTop]
              exact topWestRim101 (by omega) room (by omega)
            · by_cases mid : ((j+1:ℕ):ℤ)≤x ∧ x≤((j+1:ℕ):ℤ)+1
              · have p := middleRimShrink101 (s:=((j+1:ℕ):ℤ)) (k:=2*j-1)
                  (by omega) mid old
                rw [endTop]
                unfold clockBox100
                convert p using 1 <;> omega
              · exact rim (j+1) (by omega) (by omega) x y shape (by
                  unfold missingRim101
                  closeGeo101)
          · have p := diagonalShrink100 (s:=((j+1:ℕ):ℤ)) (k:=2*j-1) (x:=x) (y:=y)
              (by omega) (by closeGeo101) old
            unfold clockBox100
            convert p using 1 <;> omega
    · have wide : 2*(j+1)+4≤n := ready.resolve_left int
      have p := boxEdge100 (s:=((j+1:ℕ):ℤ))
        (by omega) shape (by closeGeo101)
      unfold clockBox100
      convert p using 1 <;> omega

theorem commonWithResidualAndSeed101 {t : ℕ} (big : 16≤t)
    (seed : ∀ x y, sw100 (board98 t) 18 14 x y → 0<x → 0<y →
      ¬stripe100 14 x y → clockBox100 (board98 t) 14 x y)
    (rim : ∀ h : ℕ, 14<h → h≤t-2 → ∀ x y, sw100 (board98 t) ((h:ℤ)+4) h x y →
      missingRim101 h x y → clockBox100 (board98 t) h x y) :
    Win (board98 t) (3*t-9) (4,4) (at98 t (2,1)) (at98 t (0,0)) := by
  apply commonSeatWinHeldIf99 big
  intro x y lo hi lowy hiy diag
  have b : sw100 (board98 t) (((t-2:ℕ):ℤ)+4) (t-2:ℕ) x y := by
    simp [sw100,OnBoard,board98]
    omega
  have result := reduceResidualRim101 (s:=t-2) (by omega) (by simp [board98];omega)
    seed rim x y b (Or.inl ⟨by omega,by omega⟩)
  unfold clockBox100 at result
  convert result using 1 <;> (try simp [Prod.ext_iff]) <;> omega

#print axioms reduceResidualRim101
#print axioms commonWithResidualAndSeed101
end OMA.S_oeis_a225551.SolUpper101

