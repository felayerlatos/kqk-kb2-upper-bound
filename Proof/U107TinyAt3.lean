import U107TinyData11_00
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_3 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-11,11,20⟩)
    (G : 0≤g ∧ g<3) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠3) :
    Win n 26 (tr a (d,4)) (tr a (C,3)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_11_2 room) (by decide)
  · exact liftBudget (tinyNode107_11_4 room) (by decide)
  · exact liftBudget (tinyNode107_11_7 room) (by decide)
  · exact liftBudget (tinyNode107_11_6 room) (by decide)
  · exact liftBudget (tinyNode107_11_9 room) (by decide)
  · exact liftBudget (tinyNode107_11_14 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_11_3 room) (by decide)
  · exact liftBudget (tinyNode107_11_5 room) (by decide)
  · exact liftBudget (tinyNode107_11_8 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_11_12 room) (by decide)
  · exact liftBudget (tinyNode107_11_15 room) (by decide)
  · exact liftBudget (tinyNode107_11_18 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_11_10 room) (by decide)
  · exact liftBudget (tinyNode107_11_11 room) (by decide)
  · exact liftBudget (tinyNode107_11_16 room) (by decide)
  · exact liftBudget (tinyNode107_11_13 room) (by decide)
  · exact liftBudget (tinyNode107_11_17 room) (by decide)
  · exact liftBudget (tinyNode107_11_19 room) (by decide)

#print axioms tinyAt107_3
end OMA.S_oeis_a225551.SolUpper107
