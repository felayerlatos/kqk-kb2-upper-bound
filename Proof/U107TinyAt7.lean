import U107TinyData14_01
import U107TinyData14_02
import U107TinyData14_05
import U107TinyData14_06
import U107TinyData14_07
import U107TinyData14_08
import U107TinyData14_09
import U107TinyData14_10
import U107TinyData14_11
import U107TinyData14_12
import U107TinyData14_13
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_16
import U107TinyData14_18
import U107TinyData14_20
import U107TinyData14_22
import U107TinyData14_24
import U107TinyData14_26
import U107TinyData14_32
import U107TinyData14_33
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_7 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-14,14,20⟩)
    (G : 0≤g ∧ g<7) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠7) :
    Win n 26 (tr a (d,8)) (tr a (C,7)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_14_415 room) (by decide)
  · exact liftBudget (tinyNode107_14_117 room) (by decide)
  · exact liftBudget (tinyNode107_14_78 room) (by decide)
  · exact liftBudget (tinyNode107_14_119 room) (by decide)
  · exact liftBudget (tinyNode107_14_79 room) (by decide)
  · exact liftBudget (tinyNode107_14_90 room) (by decide)
  · exact liftBudget (tinyNode107_14_80 room) (by decide)
  · exact liftBudget (tinyNode107_14_91 room) (by decide)
  · exact liftBudget (tinyNode107_14_101 room) (by decide)
  · exact liftBudget (tinyNode107_14_416 room) (by decide)
  · exact liftBudget (tinyNode107_14_445 room) (by decide)
  · exact liftBudget (tinyNode107_14_298 room) (by decide)
  · exact liftBudget (tinyNode107_14_251 room) (by decide)
  · exact liftBudget (tinyNode107_14_300 room) (by decide)
  · exact liftBudget (tinyNode107_14_353 room) (by decide)
  · exact liftBudget (tinyNode107_14_306 room) (by decide)
  · exact liftBudget (tinyNode107_14_359 room) (by decide)
  · exact liftBudget (tinyNode107_14_391 room) (by decide)
  · exact liftBudget (tinyNode107_14_417 room) (by decide)
  · exact liftBudget (tinyNode107_14_446 room) (by decide)
  · exact liftBudget (tinyNode107_14_499 room) (by decide)
  · exact liftBudget (tinyNode107_14_447 room) (by decide)
  · exact liftBudget (tinyNode107_14_502 room) (by decide)
  · exact liftBudget (tinyNode107_14_576 room) (by decide)
  · exact liftBudget (tinyNode107_14_508 room) (by decide)
  · exact liftBudget (tinyNode107_14_581 room) (by decide)
  · exact liftBudget (tinyNode107_14_625 room) (by decide)
  · exact liftBudget (tinyNode107_14_660 room) (by decide)
  · exact liftBudget (tinyNode107_14_703 room) (by decide)
  · exact liftBudget (tinyNode107_14_772 room) (by decide)
  · exact liftBudget (tinyNode107_14_707 room) (by decide)
  · exact liftBudget (tinyNode107_14_774 room) (by decide)
  · exact liftBudget (tinyNode107_14_870 room) (by decide)
  · exact liftBudget (tinyNode107_14_777 room) (by decide)
  · exact liftBudget (tinyNode107_14_873 room) (by decide)
  · exact liftBudget (tinyNode107_14_930 room) (by decide)
  · exact liftBudget (tinyNode107_14_661 room) (by decide)
  · exact liftBudget (tinyNode107_14_704 room) (by decide)
  · exact liftBudget (tinyNode107_14_1122 room) (by decide)
  · exact liftBudget (tinyNode107_14_708 room) (by decide)
  · exact liftBudget (tinyNode107_14_1123 room) (by decide)
  · exact liftBudget (tinyNode107_14_1206 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_662 room) (by decide)
  · exact liftBudget (tinyNode107_14_705 room) (by decide)
  · exact liftBudget (tinyNode107_14_773 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_1125 room) (by decide)
  · exact liftBudget (tinyNode107_14_1510 room) (by decide)
  · exact liftBudget (tinyNode107_14_1558 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_1047 room) (by decide)
  · exact liftBudget (tinyNode107_14_1124 room) (by decide)
  · exact liftBudget (tinyNode107_14_1509 room) (by decide)
  · exact liftBudget (tinyNode107_14_1126 room) (by decide)
  · exact liftBudget (tinyNode107_14_1511 room) (by decide)
  · exact liftBudget (tinyNode107_14_1559 room) (by decide)

#print axioms tinyAt107_7
end OMA.S_oeis_a225551.SolUpper107
