import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_64 : ((topBook96.toList.drop 768).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_65 : ((topBook96.toList.drop 780).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_66 : ((topBook96.toList.drop 792).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_67 : ((topBook96.toList.drop 804).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_68 : ((topBook96.toList.drop 816).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_69 : ((topBook96.toList.drop 828).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_70 : ((topBook96.toList.drop 840).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_64

end OMA.S_oeis_a225551.SolUpper96
