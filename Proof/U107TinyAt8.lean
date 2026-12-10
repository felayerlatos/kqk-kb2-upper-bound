import U107TinyData14_02
import U107TinyData14_03
import U107TinyData14_04
import U107TinyData14_07
import U107TinyData14_08
import U107TinyData14_10
import U107TinyData14_11
import U107TinyData14_12
import U107TinyData14_13
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_17
import U107TinyData14_19
import U107TinyData14_20
import U107TinyData14_21
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_26
import U107TinyData14_27
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_36
import U107TinyData14_37
import U107TinyData14_38
import U107TinyData14_39
import U107TinyData14_41
import U107TinyData14_42
import U107TinyData14_43
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_8 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-14,14,20⟩)
    (G : 0≤g ∧ g<8) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠8) :
    Win n 26 (tr a (d,9)) (tr a (C,8)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_14_672 room) (by decide)
  · exact liftBudget (tinyNode107_14_715 room) (by decide)
  · exact liftBudget (tinyNode107_14_809 room) (by decide)
  · exact liftBudget (tinyNode107_14_125 room) (by decide)
  · exact liftBudget (tinyNode107_14_162 room) (by decide)
  · exact liftBudget (tinyNode107_14_367 room) (by decide)
  · exact liftBudget (tinyNode107_14_165 room) (by decide)
  · exact liftBudget (tinyNode107_14_189 room) (by decide)
  · exact liftBudget (tinyNode107_14_394 room) (by decide)
  · exact liftBudget (tinyNode107_14_673 room) (by decide)
  · exact liftBudget (tinyNode107_14_716 room) (by decide)
  · exact liftBudget (tinyNode107_14_810 room) (by decide)
  · exact liftBudget (tinyNode107_14_468 room) (by decide)
  · exact liftBudget (tinyNode107_14_543 room) (by decide)
  · exact liftBudget (tinyNode107_14_884 room) (by decide)
  · exact liftBudget (tinyNode107_14_547 room) (by decide)
  · exact liftBudget (tinyNode107_14_597 room) (by decide)
  · exact liftBudget (tinyNode107_14_631 room) (by decide)
  · exact liftBudget (tinyNode107_14_674 room) (by decide)
  · exact liftBudget (tinyNode107_14_717 room) (by decide)
  · exact liftBudget (tinyNode107_14_811 room) (by decide)
  · exact liftBudget (tinyNode107_14_718 room) (by decide)
  · exact liftBudget (tinyNode107_14_817 room) (by decide)
  · exact liftBudget (tinyNode107_14_885 room) (by decide)
  · exact liftBudget (tinyNode107_14_823 room) (by decide)
  · exact liftBudget (tinyNode107_14_890 room) (by decide)
  · exact liftBudget (tinyNode107_14_938 room) (by decide)
  · exact liftBudget (tinyNode107_14_1008 room) (by decide)
  · exact liftBudget (tinyNode107_14_1052 room) (by decide)
  · exact liftBudget (tinyNode107_14_1135 room) (by decide)
  · exact liftBudget (tinyNode107_14_1058 room) (by decide)
  · exact liftBudget (tinyNode107_14_1146 room) (by decide)
  · exact liftBudget (tinyNode107_14_1210 room) (by decide)
  · exact liftBudget (tinyNode107_14_1153 room) (by decide)
  · exact liftBudget (tinyNode107_14_1217 room) (by decide)
  · exact liftBudget (tinyNode107_14_1273 room) (by decide)
  · exact liftBudget (tinyNode107_14_1337 room) (by decide)
  · exact liftBudget (tinyNode107_14_2020 room) (by decide)
  · exact liftBudget (tinyNode107_14_1458 room) (by decide)
  · exact liftBudget (tinyNode107_14_1395 room) (by decide)
  · exact liftBudget (tinyNode107_14_1897 room) (by decide)
  · exact liftBudget (tinyNode107_14_1515 room) (by decide)
  · exact liftBudget (tinyNode107_14_1467 room) (by decide)
  · exact liftBudget (tinyNode107_14_1756 room) (by decide)
  · exact liftBudget (tinyNode107_14_1799 room) (by decide)
  · exact liftBudget (tinyNode107_14_1606 room) (by decide)
  · exact liftBudget (tinyNode107_14_1642 room) (by decide)
  · exact liftBudget (tinyNode107_14_1696 room) (by decide)
  · exact liftBudget (tinyNode107_14_1396 room) (by decide)
  · exact liftBudget (tinyNode107_14_1701 room) (by decide)
  · exact liftBudget (tinyNode107_14_1755 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_1338 room) (by decide)
  · exact liftBudget (tinyNode107_14_1382 room) (by decide)
  · exact liftBudget (tinyNode107_14_1459 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_1703 room) (by decide)
  · exact liftBudget (tinyNode107_14_1941 room) (by decide)
  · exact liftBudget (tinyNode107_14_1977 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_1646 room) (by decide)
  · exact liftBudget (tinyNode107_14_1702 room) (by decide)
  · exact liftBudget (tinyNode107_14_1940 room) (by decide)
  · exact liftBudget (tinyNode107_14_1704 room) (by decide)
  · exact liftBudget (tinyNode107_14_1942 room) (by decide)
  · exact liftBudget (tinyNode107_14_1978 room) (by decide)

#print axioms tinyAt107_8
end OMA.S_oeis_a225551.SolUpper107
