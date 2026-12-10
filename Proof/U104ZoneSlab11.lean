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

theorem slice104_88 : ((topBook104.toList.drop 1056).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_89 : ((topBook104.toList.drop 1068).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_90 : ((topBook104.toList.drop 1080).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_91 : ((topBook104.toList.drop 1092).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_92 : ((topBook104.toList.drop 1104).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_93 : ((topBook104.toList.drop 1116).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_88

end OMA.S_oeis_a225551.SolUpper104
