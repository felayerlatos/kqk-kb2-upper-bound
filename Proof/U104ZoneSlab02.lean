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

theorem slice104_16 : ((topBook104.toList.drop 192).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_17 : ((topBook104.toList.drop 204).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_18 : ((topBook104.toList.drop 216).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_19 : ((topBook104.toList.drop 228).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_20 : ((topBook104.toList.drop 240).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_21 : ((topBook104.toList.drop 252).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_22 : ((topBook104.toList.drop 264).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_23 : ((topBook104.toList.drop 276).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_16

end OMA.S_oeis_a225551.SolUpper104
