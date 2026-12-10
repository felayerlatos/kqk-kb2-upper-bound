import CapBlock0
import CapBlock512
import CapBlock1024
import CapBlock1536
namespace OMA.S_oeis_a225551.NarrowHandoff.Cap
open AlignedHandoff
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turns_checked : ∀ i < nTurn, turnOK turn nTurn i=true := by
  have h : TurnRange 0 nTurn := (plusRange (plusRange block0 block512) (plusRange block1024 block1536))
  intro i hi;exact h i (by omega) hi
theorem initial_arcs : arcs turn nTurn (0,-2) (-3,-1) entryLimits fourChildren=true := by decide +kernel
#print axioms turns_checked
end OMA.S_oeis_a225551.NarrowHandoff.Cap
