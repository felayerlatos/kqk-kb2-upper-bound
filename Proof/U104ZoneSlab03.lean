import U104ZoneData
import U95Root
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem slice104_24 : ((topBook104.toList.drop 288).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_25 : ((topBook104.toList.drop 300).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_26 : ((topBook104.toList.drop 312).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_27 : ((topBook104.toList.drop 324).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_28 : ((topBook104.toList.drop 336).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_29 : ((topBook104.toList.drop 348).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_30 : ((topBook104.toList.drop 360).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_31 : ((topBook104.toList.drop 372).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_24

end OMA.S_oeis_a225551.SolUpper104
