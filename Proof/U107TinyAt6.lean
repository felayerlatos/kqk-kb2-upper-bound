import U107TinyData14_00
import U107TinyData14_01
import U107TinyData14_02
import U107TinyData14_03
import U107TinyData14_04
import U107TinyData14_05
import U107TinyData14_06
import U107TinyData14_07
import U107TinyData14_08
import U107TinyData14_09
import U107TinyData14_10
import U107TinyData14_12
import U107TinyData14_16
import U107TinyData14_18
import U107TinyData14_20
import U107TinyData14_21
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_6 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-14,14,20⟩)
    (G : 0≤g ∧ g<6) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠6) :
    Win n 26 (tr a (d,7)) (tr a (C,6)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_14_47 room) (by decide)
  · exact liftBudget (tinyNode107_14_51 room) (by decide)
  · exact liftBudget (tinyNode107_14_25 room) (by decide)
  · exact liftBudget (tinyNode107_14_52 room) (by decide)
  · exact liftBudget (tinyNode107_14_26 room) (by decide)
  · exact liftBudget (tinyNode107_14_37 room) (by decide)
  · exact liftBudget (tinyNode107_14_28 room) (by decide)
  · exact liftBudget (tinyNode107_14_38 room) (by decide)
  · exact liftBudget (tinyNode107_14_44 room) (by decide)
  · exact liftBudget (tinyNode107_14_990 room) (by decide)
  · exact liftBudget (tinyNode107_14_113 room) (by decide)
  · exact liftBudget (tinyNode107_14_137 room) (by decide)
  · exact liftBudget (tinyNode107_14_236 room) (by decide)
  · exact liftBudget (tinyNode107_14_140 room) (by decide)
  · exact liftBudget (tinyNode107_14_172 room) (by decide)
  · exact liftBudget (tinyNode107_14_145 room) (by decide)
  · exact liftBudget (tinyNode107_14_572 room) (by decide)
  · exact liftBudget (tinyNode107_14_385 room) (by decide)
  · exact liftBudget (tinyNode107_14_210 room) (by decide)
  · exact liftBudget (tinyNode107_14_233 room) (by decide)
  · exact liftBudget (tinyNode107_14_286 room) (by decide)
  · exact liftBudget (tinyNode107_14_237 room) (by decide)
  · exact liftBudget (tinyNode107_14_288 room) (by decide)
  · exact liftBudget (tinyNode107_14_347 room) (by decide)
  · exact liftBudget (tinyNode107_14_289 room) (by decide)
  · exact liftBudget (tinyNode107_14_348 room) (by decide)
  · exact liftBudget (tinyNode107_14_386 room) (by decide)
  · exact liftBudget (tinyNode107_14_211 room) (by decide)
  · exact liftBudget (tinyNode107_14_440 room) (by decide)
  · exact liftBudget (tinyNode107_14_769 room) (by decide)
  · exact liftBudget (tinyNode107_14_238 room) (by decide)
  · exact liftBudget (tinyNode107_14_493 room) (by decide)
  · exact liftBudget (tinyNode107_14_571 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_212 room) (by decide)
  · exact liftBudget (tinyNode107_14_234 room) (by decide)
  · exact liftBudget (tinyNode107_14_287 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_495 room) (by decide)
  · exact liftBudget (tinyNode107_14_865 room) (by decide)
  · exact liftBudget (tinyNode107_14_928 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_442 room) (by decide)
  · exact liftBudget (tinyNode107_14_494 room) (by decide)
  · exact liftBudget (tinyNode107_14_864 room) (by decide)
  · exact liftBudget (tinyNode107_14_496 room) (by decide)
  · exact liftBudget (tinyNode107_14_866 room) (by decide)
  · exact liftBudget (tinyNode107_14_929 room) (by decide)

#print axioms tinyAt107_6
end OMA.S_oeis_a225551.SolUpper107
