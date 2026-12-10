import U107TinyData14_05
import U107TinyData14_07
import U107TinyData14_13
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_16
import U107TinyData14_18
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_25
import U107TinyData14_27
import U107TinyData14_28
import U107TinyData14_29
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_36
import U107TinyData14_37
import U107TinyData14_38
import U107TinyData14_39
import U107TinyData14_40
import U107TinyData14_41
import U107TinyData14_42
import U107TinyData14_43
import U107TinyData14_44
import U107TinyData14_45
import U107TinyData14_46
import U107TinyData14_47
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_9 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-14,14,20⟩)
    (G : 0≤g ∧ g<9) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠9) :
    Win n 26 (tr a (d,10)) (tr a (C,9)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=8 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_14_697 room) (by decide)
  · exact liftBudget (tinyNode107_14_1092 room) (by decide)
  · exact liftBudget (tinyNode107_14_1175 room) (by decide)
  · exact liftBudget (tinyNode107_14_273 room) (by decide)
  · exact liftBudget (tinyNode107_14_333 room) (by decide)
  · exact liftBudget (tinyNode107_14_607 room) (by decide)
  · exact liftBudget (tinyNode107_14_337 room) (by decide)
  · exact liftBudget (tinyNode107_14_613 room) (by decide)
  · exact liftBudget (tinyNode107_14_644 room) (by decide)
  · exact liftBudget (tinyNode107_14_1031 room) (by decide)
  · exact liftBudget (tinyNode107_14_1093 room) (by decide)
  · exact liftBudget (tinyNode107_14_1176 room) (by decide)
  · exact liftBudget (tinyNode107_14_753 room) (by decide)
  · exact liftBudget (tinyNode107_14_846 room) (by decide)
  · exact liftBudget (tinyNode107_14_1248 room) (by decide)
  · exact liftBudget (tinyNode107_14_857 room) (by decide)
  · exact liftBudget (tinyNode107_14_1253 room) (by decide)
  · exact liftBudget (tinyNode107_14_1304 room) (by decide)
  · exact liftBudget (tinyNode107_14_1369 room) (by decide)
  · exact liftBudget (tinyNode107_14_1427 room) (by decide)
  · exact liftBudget (tinyNode107_14_1480 room) (by decide)
  · exact liftBudget (tinyNode107_14_1101 room) (by decide)
  · exact liftBudget (tinyNode107_14_1177 room) (by decide)
  · exact liftBudget (tinyNode107_14_1249 room) (by decide)
  · exact liftBudget (tinyNode107_14_1187 room) (by decide)
  · exact liftBudget (tinyNode107_14_1254 room) (by decide)
  · exact liftBudget (tinyNode107_14_1305 room) (by decide)
  · exact liftBudget (tinyNode107_14_1828 room) (by decide)
  · exact liftBudget (tinyNode107_14_1670 room) (by decide)
  · exact liftBudget (tinyNode107_14_1714 room) (by decide)
  · exact liftBudget (tinyNode107_14_1431 room) (by decide)
  · exact liftBudget (tinyNode107_14_1483 room) (by decide)
  · exact liftBudget (tinyNode107_14_1536 room) (by decide)
  · exact liftBudget (tinyNode107_14_1489 room) (by decide)
  · exact liftBudget (tinyNode107_14_1542 room) (by decide)
  · exact liftBudget (tinyNode107_14_1589 room) (by decide)
  · exact liftBudget (tinyNode107_14_1632 room) (by decide)
  · exact liftBudget (tinyNode107_14_1865 room) (by decide)
  · exact liftBudget (tinyNode107_14_1909 room) (by decide)
  · exact liftBudget (tinyNode107_14_1680 room) (by decide)
  · exact liftBudget (tinyNode107_14_1721 room) (by decide)
  · exact liftBudget (tinyNode107_14_1768 room) (by decide)
  · exact liftBudget (tinyNode107_14_2053 room) (by decide)
  · exact liftBudget (tinyNode107_14_1957 room) (by decide)
  · exact liftBudget (tinyNode107_14_1809 room) (by decide)
  · exact liftBudget (tinyNode107_14_2008 room) (by decide)
  · exact liftBudget (tinyNode107_14_1866 room) (by decide)
  · exact liftBudget (tinyNode107_14_1910 room) (by decide)
  · exact liftBudget (tinyNode107_14_1878 room) (by decide)
  · exact liftBudget (tinyNode107_14_1918 room) (by decide)
  · exact liftBudget (tinyNode107_14_2084 room) (by decide)
  · exact liftBudget (tinyNode107_14_2054 room) (by decide)
  · exact liftBudget (tinyNode107_14_1958 room) (by decide)
  · exact liftBudget (tinyNode107_14_2108 room) (by decide)
  · exact liftBudget (tinyNode107_14_2009 room) (by decide)
  · exact liftBudget (tinyNode107_14_1867 room) (by decide)
  · exact liftBudget (tinyNode107_14_1911 room) (by decide)
  · exact liftBudget (tinyNode107_14_1879 room) (by decide)
  · exact liftBudget (tinyNode107_14_2046 room) (by decide)
  · exact liftBudget (tinyNode107_14_2141 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_1829 room) (by decide)
  · exact liftBudget (tinyNode107_14_1868 room) (by decide)
  · exact liftBudget (tinyNode107_14_1912 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_2055 room) (by decide)
  · exact liftBudget (tinyNode107_14_2143 room) (by decide)
  · exact liftBudget (tinyNode107_14_2159 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_2031 room) (by decide)
  · exact liftBudget (tinyNode107_14_2047 room) (by decide)
  · exact liftBudget (tinyNode107_14_2142 room) (by decide)
  · exact liftBudget (tinyNode107_14_2056 room) (by decide)
  · exact liftBudget (tinyNode107_14_2144 room) (by decide)
  · exact liftBudget (tinyNode107_14_2177 room) (by decide)

#print axioms tinyAt107_9
end OMA.S_oeis_a225551.SolUpper107
