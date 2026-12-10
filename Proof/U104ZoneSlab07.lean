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

theorem slice104_56 : ((topBook104.toList.drop 672).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_57 : ((topBook104.toList.drop 684).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_58 : ((topBook104.toList.drop 696).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_59 : ((topBook104.toList.drop 708).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_60 : ((topBook104.toList.drop 720).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_61 : ((topBook104.toList.drop 732).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_62 : ((topBook104.toList.drop 744).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_63 : ((topBook104.toList.drop 756).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_56

end OMA.S_oeis_a225551.SolUpper104
