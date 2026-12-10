import U107TinyData12_00
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_4 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-12,12,20⟩)
    (G : 0≤g ∧ g<4) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠4) :
    Win n 26 (tr a (d,5)) (tr a (C,4)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_12_8 room) (by decide)
  · exact liftBudget (tinyNode107_12_11 room) (by decide)
  · exact liftBudget (tinyNode107_12_15 room) (by decide)
  · exact liftBudget (tinyNode107_12_14 room) (by decide)
  · exact liftBudget (tinyNode107_12_4 room) (by decide)
  · exact liftBudget (tinyNode107_12_21 room) (by decide)
  · exact liftBudget (tinyNode107_12_20 room) (by decide)
  · exact liftBudget (tinyNode107_12_22 room) (by decide)
  · exact liftBudget (tinyNode107_12_23 room) (by decide)
  · exact liftBudget (tinyNode107_12_9 room) (by decide)
  · exact liftBudget (tinyNode107_12_12 room) (by decide)
  · exact liftBudget (tinyNode107_12_26 room) (by decide)
  · exact liftBudget (tinyNode107_12_24 room) (by decide)
  · exact liftBudget (tinyNode107_12_27 room) (by decide)
  · exact liftBudget (tinyNode107_12_31 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_12_10 room) (by decide)
  · exact liftBudget (tinyNode107_12_13 room) (by decide)
  · exact liftBudget (tinyNode107_12_16 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_12_29 room) (by decide)
  · exact liftBudget (tinyNode107_12_33 room) (by decide)
  · exact liftBudget (tinyNode107_12_35 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_12_25 room) (by decide)
  · exact liftBudget (tinyNode107_12_28 room) (by decide)
  · exact liftBudget (tinyNode107_12_32 room) (by decide)
  · exact liftBudget (tinyNode107_12_30 room) (by decide)
  · exact liftBudget (tinyNode107_12_34 room) (by decide)
  · exact liftBudget (tinyNode107_12_36 room) (by decide)

#print axioms tinyAt107_4
end OMA.S_oeis_a225551.SolUpper107
