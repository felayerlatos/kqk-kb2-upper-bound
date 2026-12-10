import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_48 : ((topBook96.toList.drop 576).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_49 : ((topBook96.toList.drop 588).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_50 : ((topBook96.toList.drop 600).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_51 : ((topBook96.toList.drop 612).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_52 : ((topBook96.toList.drop 624).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_53 : ((topBook96.toList.drop 636).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_54 : ((topBook96.toList.drop 648).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_55 : ((topBook96.toList.drop 660).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_48

end OMA.S_oeis_a225551.SolUpper96
