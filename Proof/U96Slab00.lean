import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_0 : ((topBook96.toList.drop 0).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_1 : ((topBook96.toList.drop 12).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_2 : ((topBook96.toList.drop 24).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_3 : ((topBook96.toList.drop 36).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_4 : ((topBook96.toList.drop 48).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_5 : ((topBook96.toList.drop 60).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_6 : ((topBook96.toList.drop 72).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_7 : ((topBook96.toList.drop 84).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_0

end OMA.S_oeis_a225551.SolUpper96
