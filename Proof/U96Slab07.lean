import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_56 : ((topBook96.toList.drop 672).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_57 : ((topBook96.toList.drop 684).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_58 : ((topBook96.toList.drop 696).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_59 : ((topBook96.toList.drop 708).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_60 : ((topBook96.toList.drop 720).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_61 : ((topBook96.toList.drop 732).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_62 : ((topBook96.toList.drop 744).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_63 : ((topBook96.toList.drop 756).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_56

end OMA.S_oeis_a225551.SolUpper96
