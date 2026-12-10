import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_16 : ((topBook96.toList.drop 192).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_17 : ((topBook96.toList.drop 204).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_18 : ((topBook96.toList.drop 216).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_19 : ((topBook96.toList.drop 228).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_20 : ((topBook96.toList.drop 240).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_21 : ((topBook96.toList.drop 252).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_22 : ((topBook96.toList.drop 264).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_23 : ((topBook96.toList.drop 276).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_16

end OMA.S_oeis_a225551.SolUpper96
