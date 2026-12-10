import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_40 : ((topBook96.toList.drop 480).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_41 : ((topBook96.toList.drop 492).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_42 : ((topBook96.toList.drop 504).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_43 : ((topBook96.toList.drop 516).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_44 : ((topBook96.toList.drop 528).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_45 : ((topBook96.toList.drop 540).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_46 : ((topBook96.toList.drop 552).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_47 : ((topBook96.toList.drop 564).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_40

end OMA.S_oeis_a225551.SolUpper96
