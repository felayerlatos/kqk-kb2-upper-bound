import TurnBlock0
import TurnBlock512
import TurnBlock1024
import TurnBlock1536
import TurnBlock2048
import TurnBlock2560
import TurnBlock3072
namespace OMA.S_oeis_a225551.AlignedHandoff
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turns_checked : ∀ i < nTurn, turnOK turn nTurn i=true := by
  have h : TurnRange 0 nTurn := (plusRange (plusRange block0 (plusRange block512 block1024)) (plusRange (plusRange block1536 block2048) (plusRange block2560 block3072)))
  intro i hi;exact h i (by omega) hi
theorem initial_arcs : arcs turn nTurn (0,2) (3,1) entryLimits fourChildren=true := by decide +kernel
#print axioms turns_checked
end OMA.S_oeis_a225551.AlignedHandoff
