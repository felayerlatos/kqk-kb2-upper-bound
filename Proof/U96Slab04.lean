import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_32 : ((topBook96.toList.drop 384).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_33 : ((topBook96.toList.drop 396).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_34 : ((topBook96.toList.drop 408).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_35 : ((topBook96.toList.drop 420).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_36 : ((topBook96.toList.drop 432).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_37 : ((topBook96.toList.drop 444).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_38 : ((topBook96.toList.drop 456).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_39 : ((topBook96.toList.drop 468).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_32

end OMA.S_oeis_a225551.SolUpper96
