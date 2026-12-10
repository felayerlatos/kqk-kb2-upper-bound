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

theorem slice104_40 : ((topBook104.toList.drop 480).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_41 : ((topBook104.toList.drop 492).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_42 : ((topBook104.toList.drop 504).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_43 : ((topBook104.toList.drop 516).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_44 : ((topBook104.toList.drop 528).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_45 : ((topBook104.toList.drop 540).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_46 : ((topBook104.toList.drop 552).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_47 : ((topBook104.toList.drop 564).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_40

end OMA.S_oeis_a225551.SolUpper104
