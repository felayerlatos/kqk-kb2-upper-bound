import NearWestAllDepth
import FifthWideData

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 10000000

def jointSkipNW (t : ℕ) (i x y : ℤ) : Prop :=
  skipFifth5 t i x y ∨ allDepthSkipNW t i x y

theorem remainingCutNW {t : ℕ} {i x y : ℤ}
    (w : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y)
    (old : ¬closedAt105 ((t:ℤ)-2) i x y)
    (lo : 1≤y) (hi : y≤(t:ℤ)-7) (left : ¬jointSkipNW t i x y) :
    9≤x ∧ 1≤y ∧ y≤(t:ℤ)-8 := by
  have shy : y≠(t:ℤ)-7 := fun e => left (Or.inl e)
  have cont : y≤(t:ℤ)-8 := by omega
  have nn := w.1.1
  have notZero : x≠0 := fun a => old (Or.inr (Or.inl a))
  have notSmall : ¬x≤8 := fun a => left (Or.inr ⟨by omega,a,lo,cont⟩)
  exact ⟨by omega,lo,cont⟩

/-- Combining the independently closed fifth row with the all-depth
near-west band does not alter the root clock. The remaining original
left branch can only launch a recut deeper than row five and x≥9. -/
theorem leftJointNW {t : ℕ} (big : 38≤t)
    (R : leftRemainderSkipNW t (jointSkipNW t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (jointSkipNW t) ?_ R
  intro i x y on near sw cap ready
  rcases ready with r|d
  · change y=(t:ℤ)-7 at r
    subst y
    exact fifthWholeBoard98 (by omega) on near cap sw
  · exact allDepthBoardNW big d on near

#print axioms remainingCutNW
#print axioms leftJointNW
end OMA.S_oeis_a225551.NearWestTrial
