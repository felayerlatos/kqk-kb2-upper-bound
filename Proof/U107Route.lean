import U107HighLip
import U107Pivot

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper106
set_option maxHeartbeats 9700000
set_option linter.unnecessarySeqFocus false

/-- The remaining shelf has fixed coordinates relative to the genuine
North edge: f may be anywhere in the two certified side reserves. -/
def lowReceiver107 : Prop :=
  ∀ {n k : ℕ} {r j c f g : ℤ},
    OnBoard n (j,r+1) → sw100 n c r f g → bank107 0 n k r j f →
    |j-f|≤2 → |j+2-c|≤1 → 1≤c-f → c-f≤3 →
    ¬ deepEnough107 r g → g≤9 →
    Win n k (j,r+1) (c,r) (f,g)

theorem finish107 (low : lowReceiver107) : lipReceiver107 := by
  intro n k r j c f g W sw funds lag fit lo hi near
  by_cases tall : 10≤g
  · exact highLip107 funds sw fit ⟨lo,hi⟩ tall near
  · exact low W sw funds lag fit lo hi near (by omega)

theorem pivotRoute107 (low : lowReceiver107) {n k : ℕ} {r j c f g : ℤ}
    (W : OnBoard n (j,r+1)) (old : box107 n c r f g)
    (ready : pivotReady107 n k r j f g) :
    Win n k (j,r+1) (c,r) (f,g) := by
  apply pivot107 W old ready
  intro k' a I F G smaller fund ow se
  have N : 3≤f-2 ∧ f-2+3<n := by
    rcases ready with ⟨n0,r0,r1,top,deep,jl,fl,right,clock⟩
    have x := le_max_right j f
    have g0:=(boxInside107 old).1.2.2.1
    omega
  exact byCycles107 (finish107 low) fund ow N (Or.inr se)

def afterPivotRemaining107 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) → 3≤c → c<(board98 t:ℤ) →
    1≤c-f → c-f≤4 → |j-f|≤3 → sw100 (board98 t) c (y+2) f g →
    2≤f → (g≠0 ∨ y+2≤6) → ¬ northReady106 t y f g →
    ¬ diagReady106 t y j c f g →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    ¬ pivotReady107 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j f g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem rootLeftPivot107 {t : ℕ} (large : 16≤t) (low : lowReceiver107)
    (tail : afterPivotRemaining107 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine rootLeftWithRemaining106 large ?_
  intro y lo hi j c f g W C C1 df df1 lag pos f1 z p d cash
  by_cases can : pivotReady107 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j f g
  · have h : y+2+1=y+3 := by omega
    have w := pivotRoute107 low (by rwa [h]) (Or.inl pos) can
    simpa only [h] using w
  · exact tail y lo hi j c f g W C C1 df df1 lag pos f1 z p d cash can

#print axioms finish107
#print axioms pivotRoute107
#print axioms rootLeftPivot107
end OMA.S_oeis_a225551.SolUpper107
