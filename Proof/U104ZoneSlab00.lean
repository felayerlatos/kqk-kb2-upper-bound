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

theorem slice104_0 : ((topBook104.toList.drop 0).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_1 : ((topBook104.toList.drop 12).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_2 : ((topBook104.toList.drop 24).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_3 : ((topBook104.toList.drop 36).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_4 : ((topBook104.toList.drop 48).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_5 : ((topBook104.toList.drop 60).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_6 : ((topBook104.toList.drop 72).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_7 : ((topBook104.toList.drop 84).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_0

end OMA.S_oeis_a225551.SolUpper104
