import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_24 : ((topBook96.toList.drop 288).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_25 : ((topBook96.toList.drop 300).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_26 : ((topBook96.toList.drop 312).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_27 : ((topBook96.toList.drop 324).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_28 : ((topBook96.toList.drop 336).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_29 : ((topBook96.toList.drop 348).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_30 : ((topBook96.toList.drop 360).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_31 : ((topBook96.toList.drop 372).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_24

end OMA.S_oeis_a225551.SolUpper96
