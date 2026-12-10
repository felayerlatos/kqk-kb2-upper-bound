import FastNorthDeepChunked
import FastNorthDockGeometry
import FastNorthSeamGeometry

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 22000000

theorem actualDeepApply : ApplyDeep := @deepNorthApply
theorem actualDeepDock : FastDock := fastDockFromNorth actualDeepApply

def postUniversalSkip (t : ℕ) (i x y : ℤ) : Prop :=
  postSeventhSkip t i x y ∨ deepFastSkipGeom t i x y ∨ interiorSwitchSkipGeom t i x y ∨
    fastSeamSkipGeom t i x y

theorem leftAfterUniversal75 {t : ℕ} (big : 38≤t) (R : leftRemainderSkipNW t (postUniversalSkip t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (postUniversalSkip t) ?_ R
  intro i x y on close sw cap ok
  rcases ok with (((eq|deep)|eq|middle|hybrid|west)|eq)|fast|switch|seam
  · change y=(t:ℤ)-7 at eq
    subst y
    exact fifthWholeBoard98 (by omega) on close cap sw
  · exact allDepthBoardNW big deep on close
  · subst y
    exact sixthWholeBoard75 big on close cap sw
  · exact middleAndSeamBoard big middle on close cap
  · exact hybridBoard big hybrid on close cap
  · exact widerWestBoard big west on close
  · subst y
    exact seventhWholeBoard75 big on close cap sw
  · exact deepFastBoardWith actualDeepDock big fast on close
  · exact interiorSwitchBoardWith actualDeepDock actualDeepApply big switch on close
  · exact fastSeamBoardWith actualDeepDock big seam close cap

/-- Both complete newly covered ranks at the original clock. -/
theorem eighthNinthWhole75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (wo : OnBoard (board98 t) (i,(t:ℤ)-1)) (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (sw : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y)
    (row : y=(t:ℤ)-10 ∨ y=(t:ℤ)-11) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  have xp := sw.1.1
  have J := abs_le.mp lag
  by_cases zero : x=0
  · exact knownReceivers105 (by omega) wo lag sw (Or.inr (Or.inl zero))
  by_cases xs : x≤(t:ℤ)-1
  · exact interiorSwitchBoardWith actualDeepDock actualDeepApply big (by unfold interiorSwitchSkipGeom;omega) wo lag
  · exact fastSeamBoardWith actualDeepDock big (by unfold fastSeamSkipGeom;omega) lag cap

theorem residualStartsAtTen75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (bo : OnBoard (board98 t) (x,y)) (deep : y≤(t:ℤ)-7)
    (old : ¬closedAt105 ((t:ℤ)-2) i x y)
    (res : ¬postUniversalSkip t i x y) : 10≤(t:ℤ)-2-y := by
  have xp := bo.1
  have nz : x≠0 := fun e=>old (Or.inr (Or.inl e))
  have J := abs_le.mp lag
  have fifth : y≠(t:ℤ)-7 := by
    intro e
    apply res
    exact Or.inl (Or.inl (Or.inl (Or.inl e)))
  have six : y≠(t:ℤ)-8 := by
    intro e
    apply res
    exact Or.inl (Or.inl (Or.inr (Or.inl e)))
  have seven : y≠(t:ℤ)-9 := by
    intro e
    apply res
    exact Or.inl (Or.inr e)
  by_contra tooEarly
  have eightNine : y=(t:ℤ)-10 ∨ y=(t:ℤ)-11 := by omega
  apply res
  by_cases west : x≤(t:ℤ)-1
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold interiorSwitchSkipGeom
    omega
  · refine Or.inr (Or.inr (Or.inr ?_))
    unfold fastSeamSkipGeom
    omega

#print axioms eighthNinthWhole75
#print axioms leftAfterUniversal75
#print axioms residualStartsAtTen75
end OMA.S_oeis_a225551.NearWestTrial
