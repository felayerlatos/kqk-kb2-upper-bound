import Check00
import Check01
import Check02
import Check03
import Check04
import Check05
import Check06
import Check07
import Check08
import Check09
import Check10
import Check11
import Check12
import Check13
import Check14
import Check15
import Check16
import Check17
namespace OMA.S_oeis_a225551.TimedHandoff
set_option maxHeartbeats 0
set_option maxRecDepth 120000
theorem landing_checks : (List.range Nsig).all linkOK=true := by decide +kernel
theorem bottom_checks : (List.range Nleaf).all (leafOK leaf Nleaf)=true := by
  have h : Valid 0 9059 := (joinRanges (joinRanges (joinRanges (joinRanges segment0 segment512) (joinRanges segment1024 segment1536)) (joinRanges (joinRanges segment2048 segment2560) (joinRanges segment3072 (joinRanges segment3584 segment4096)))) (joinRanges (joinRanges (joinRanges segment4608 segment5120) (joinRanges segment5632 segment6144)) (joinRanges (joinRanges segment6656 segment7168) (joinRanges segment7680 (joinRanges segment8192 segment8704)))))
  simp only [List.all_eq_true,List.mem_range];intro i hi;exact h i (by omega) hi
#print axioms bottom_checks
end OMA.S_oeis_a225551.TimedHandoff
