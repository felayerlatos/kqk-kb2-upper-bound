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

theorem slice104_48 : ((topBook104.toList.drop 576).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_49 : ((topBook104.toList.drop 588).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_50 : ((topBook104.toList.drop 600).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_51 : ((topBook104.toList.drop 612).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_52 : ((topBook104.toList.drop 624).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_53 : ((topBook104.toList.drop 636).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_54 : ((topBook104.toList.drop 648).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
theorem slice104_55 : ((topBook104.toList.drop 660).take 12).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide

#print axioms slice104_48

end OMA.S_oeis_a225551.SolUpper104
