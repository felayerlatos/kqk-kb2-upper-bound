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

theorem slice104_72 : ((topBook104.toList.drop 864).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_73 : ((topBook104.toList.drop 876).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_74 : ((topBook104.toList.drop 888).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_75 : ((topBook104.toList.drop 900).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_76 : ((topBook104.toList.drop 912).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_77 : ((topBook104.toList.drop 924).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_78 : ((topBook104.toList.drop 936).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_79 : ((topBook104.toList.drop 948).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_72

end OMA.S_oeis_a225551.SolUpper104
