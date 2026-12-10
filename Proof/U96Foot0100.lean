import U94Finish
import U95Root

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_22 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,2⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

#print axioms seat96_22

end OMA.S_oeis_a225551.SolUpper96
