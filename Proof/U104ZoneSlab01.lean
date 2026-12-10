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

theorem slice104_8 : ((topBook104.toList.drop 96).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_9 : ((topBook104.toList.drop 108).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_10 : ((topBook104.toList.drop 120).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_11 : ((topBook104.toList.drop 132).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_12 : ((topBook104.toList.drop 144).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_13 : ((topBook104.toList.drop 156).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_14 : ((topBook104.toList.drop 168).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_15 : ((topBook104.toList.drop 180).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_8

end OMA.S_oeis_a225551.SolUpper104
