import U95Root
import U96Data

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice96_8 : ((topBook96.toList.drop 96).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_9 : ((topBook96.toList.drop 108).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_10 : ((topBook96.toList.drop 120).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_11 : ((topBook96.toList.drop 132).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_12 : ((topBook96.toList.drop 144).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_13 : ((topBook96.toList.drop 156).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_14 : ((topBook96.toList.drop 168).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
theorem slice96_15 : ((topBook96.toList.drop 180).take 12).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide

#print axioms slice96_8

end OMA.S_oeis_a225551.SolUpper96
