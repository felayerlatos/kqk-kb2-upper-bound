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

theorem slice104_32 : ((topBook104.toList.drop 384).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_33 : ((topBook104.toList.drop 396).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_34 : ((topBook104.toList.drop 408).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_35 : ((topBook104.toList.drop 420).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_36 : ((topBook104.toList.drop 432).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_37 : ((topBook104.toList.drop 444).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_38 : ((topBook104.toList.drop 456).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_39 : ((topBook104.toList.drop 468).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_32

end OMA.S_oeis_a225551.SolUpper104
