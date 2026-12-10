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

theorem slice104_80 : ((topBook104.toList.drop 960).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_81 : ((topBook104.toList.drop 972).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_82 : ((topBook104.toList.drop 984).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_83 : ((topBook104.toList.drop 996).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_84 : ((topBook104.toList.drop 1008).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_85 : ((topBook104.toList.drop 1020).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_86 : ((topBook104.toList.drop 1032).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_87 : ((topBook104.toList.drop 1044).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_80

end OMA.S_oeis_a225551.SolUpper104
