import PivotBlock0
import PivotBlock512
import PivotBlock1024
namespace OMA.S_oeis_a225551.NarrowHandoff
open AlignedHandoff
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem turns_checked : ∀ i < nTurn, turnOK turn nTurn i=true := by
  have h : TurnRange 0 nTurn := (plusRange block0 (plusRange block512 block1024))
  intro i hi;exact h i (by omega) hi
theorem initial_arcs : arcs turn nTurn (-2,0) (-1,-3) entryLimits fourChildren=true := by decide +kernel
#print axioms turns_checked
end OMA.S_oeis_a225551.NarrowHandoff
