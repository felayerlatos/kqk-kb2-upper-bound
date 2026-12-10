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

theorem slice104_64 : ((topBook104.toList.drop 768).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_65 : ((topBook104.toList.drop 780).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_66 : ((topBook104.toList.drop 792).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_67 : ((topBook104.toList.drop 804).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_68 : ((topBook104.toList.drop 816).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_69 : ((topBook104.toList.drop 828).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_70 : ((topBook104.toList.drop 840).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_71 : ((topBook104.toList.drop 852).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_64

end OMA.S_oeis_a225551.SolUpper104
