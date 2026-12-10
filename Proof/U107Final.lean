import U107LowLip

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolLower90 SolUpper97 SolUpper98 SolUpper100
set_option maxHeartbeats 8000000

/-- Every legal Black reply is covered within the inherited budget.
The bounded north shelf is now closed. There is no tail hypothesis. -/
theorem pivotClosed107 {n k : ℕ} {r j c f g : ℤ}
    (W : OnBoard n (j,r+1)) (old : box107 n c r f g)
    (ready : pivotReady107 n k r j f g) :
    Win n k (j,r+1) (c,r) (f,g) :=
  pivotRoute107 lowReceiverClosed107 W old ready

/-- An explicitly scalable band, not a fit to two boards. In this
band the roof is s/2+O(1), the last depth can be s/4+O(1), and
the approach is angular. All three opening reserves are then linear. -/
theorem scalableBand107 {n : ℕ} {s r j c f g : ℤ}
    (size : (n:ℤ)=2*s+3 ∧ 172≤s) (roof : s≤2*r ∧ 2*r≤s+4)
    (files : r-3≤j ∧ j≤r+3 ∧ r-3≤f ∧ f≤r+3)
    (near : |j-f|≤3) (depth : 0≤g ∧ 4*g≤s+8)
    (W : OnBoard n (j,r+1)) (old : sw100 n c r f g) :
    Win n (s+r-2).toNat (j,r+1) (c,r) (f,g) := by
  have l : lag107 j f≤3 := max_le (by decide) near
  have x : max j f≤r+3 := max_le files.2.1 files.2.2.2
  exact pivotClosed107 W (Or.inl old)
    (by unfold pivotReady107; obtain ⟨a,b⟩ := size; obtain ⟨u,v⟩ := roof
        obtain ⟨p,q,i,j⟩ := files; obtain ⟨h,k⟩ := depth
        exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
          by omega,by omega⟩)

/-- All eight actual downstream replies in the 343-board replay
are members of this rectangle; the ninth seat is harmless too. -/
theorem recut343107 {f g : ℤ} (xs : 84≤f ∧ f≤86) (ys : 42≤g ∧ g≤44)
    (old : sw100 343 87 86 f g) :
    Win 343 254 (84,87) (87,86) (f,g) := by
  refine pivotClosed107 (by unfold OnBoard; decide) (Or.inl old) ?_
  have x : f=84 ∨ f=85 ∨ f=86 := by omega
  have y : g=42 ∨ g=43 ∨ g=44 := by omega
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> unfold pivotReady107 lag107 <;> decide

theorem recut655107 {f g : ℤ} (xs : 161≤f ∧ f≤163) (ys : 81≤g ∧ g≤83)
    (old : sw100 655 164 164 f g) :
    Win 655 488 (163,165) (164,164) (f,g) := by
  refine pivotClosed107 (by unfold OnBoard; decide) (Or.inl old) ?_
  have x : f=161 ∨ f=162 ∨ f=163 := by omega
  have y : g=81 ∨ g=82 ∨ g=83 := by omega
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> unfold pivotReady107 lag107 <;> decide

theorem rootLeftResidual107 {t : ℕ} (large : 16≤t) (tail : afterPivotRemaining107 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) :=
  rootLeftPivot107 large lowReceiverClosed107 tail

/-- Conditional update only. The Black reply is legal and the budget is
identical to the other replies; all remaining cases are in tail. -/
theorem kb2LeftWhen107 {t : ℕ} (large : 16≤t) (tail : afterPivotRemaining107 t) :
    let n := board98 t
    let b := at98 t (-1,0)
    BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) b ∧
    upperT90 n=3*t-4 ∧ Win n (upperT90 n-1) (1,1) (1,0) b := by
  dsimp only
  have clock : upperT90 (board98 t)=3*t-4 := by simp [upperT90,board98];omega
  refine ⟨(rootFirstBlack97 (by omega) (by simp [board98];omega)).2 ?_,clock,?_⟩
  · have eq : ((at98 t (-1,0)).1-(t:ℤ),(at98 t (-1,0)).2-(t:ℤ))=((-1,0):P45) := by
      simp [at98,add45]
    rw [eq]
    decide
  · rw [clock,show 3*t-4-1=3*t-5 by omega]
    exact rootLeftResidual107 large tail

#print axioms pivotClosed107
#print axioms scalableBand107
#print axioms recut343107
#print axioms recut655107
#print axioms kb2LeftWhen107
end OMA.S_oeis_a225551.SolUpper107
