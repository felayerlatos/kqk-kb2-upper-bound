import SixthMarchTail
import Round10SurgicalMarch

namespace OMA.S_oeis_a225551.Round11FullOrigClock
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper109
open WindowsSol FifthRecovery SixthRecovery Round10SurgicalMarch

/-- Bridge 1: All `wideFiveNonLocal75` states (every SW-box state outside the 4 old seams)
are proved at exact original clock `2*t-5` by the public theorem `SixthRecovery.tailOutsideFour`. -/
theorem nonLocal_bridge {t : ℕ} (T : 38 ≤ t) : wideFiveNonLocal75 t := by
  intro i x y W lo hi cap B good
  exact SixthRecovery.tailOutsideFour T
    (by simpa [board98] using W)
    lo hi cap
    (by simpa [swBox, sw100, board98] using B)
    (by simpa [localRemainingFour, detourRemainingFour] using good)

/-- Bridge 2: The first five Black replies after `1. Kb2` are paid at exact original clock `3*t-5`
by `FifthRecovery.firstFiveReplies75`. -/
theorem five_bridge {t : ℕ} (T : 38 ≤ t) : RepliesPaid t originalFive := by
  obtain ⟨a, b, c, d, e⟩ := FifthRecovery.firstFiveReplies75 T
  intro p hp
  simp only [originalFive, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simpa [rootBoard, rootBlack, board98, at98, add45] using a.2
  · simpa [rootBoard, rootBlack, board98, at98, add45] using b.2
  · simpa [rootBoard, rootBlack, board98, at98, add45] using d.2
  · simpa [rootBoard, rootBlack, board98, at98, add45] using e.2
  · simpa [rootBoard, rootBlack, board98, at98, add45] using c.2

/-- Bridge 3: The good centre child of the sixth reply mount is paid at exact original clock `3*t-6`
by `SixthRecovery.lastGoodCentre75`. -/
theorem goodCentre_bridge {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ), (t:ℤ)) := by
  simpa [Goal109, board98, at98, add45] using SixthRecovery.lastGoodCentre75 T

/-- Bridge 4: The good right child of the sixth reply mount is paid at exact original clock `3*t-6`
by `SixthRecovery.lastGoodRight75`. -/
theorem goodRight_bridge {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ)+2, (t:ℤ)) := by
  simpa [Goal109, board98, at98, add45] using SixthRecovery.lastGoodRight75 T

/-- **UNCONDITIONAL ORIGINAL-CLOCK MASTER THEOREM (ALL 6 REPLIES OF `Kb2`, `n = 2*t-1 ≥ 75`)**:
No extra proof hypotheses remain; only `38 ≤ t` (`n ≥ 75`). Exact original clock `3*t - 4`. -/
theorem kb2_all_six_orig_unconditional {t : ℕ} (T : 38 ≤ t) :
    Win (rootBoard t) (3*t-4) (0, 0) (1, 0) ((t:ℤ), (t:ℤ)) :=
  kb2_all_six_orig_clock T
    (five_bridge T)
    (nonLocal_bridge T)
    (goodCentre_bridge T)
    (goodRight_bridge T)

/-- Unfolded board size `2*t - 1` statement with explicit start validity. -/
theorem kb2_all_six_orig_unconditional_2t1 {t : ℕ} (T : 38 ≤ t) :
    Start (2*t-1) (0, 0) (1, 0) ((t:ℤ), (t:ℤ)) ∧
    Win (2*t-1) (3*t-4) (0, 0) (1, 0) ((t:ℤ), (t:ℤ)) :=
  ⟨namedStartValid T, kb2_all_six_orig_unconditional T⟩

#check @kb2_all_six_orig_unconditional
#check @kb2_all_six_orig_unconditional_2t1
#print axioms nonLocal_bridge
#print axioms five_bridge
#print axioms goodCentre_bridge
#print axioms goodRight_bridge
#print axioms kb2_all_six_orig_unconditional
#print axioms kb2_all_six_orig_unconditional_2t1

end OMA.S_oeis_a225551.Round11FullOrigClock
