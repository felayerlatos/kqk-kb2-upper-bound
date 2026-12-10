import U107TinyData14_10
import U107TinyData14_12
import U107TinyData14_18
import U107TinyData14_20
import U107TinyData14_21
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_30
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_36
import U107TinyData14_37
import U107TinyData14_38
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

theorem tinyAt107_10 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-14,14,20⟩)
    (G : 0≤g ∧ g<10) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠10) :
    Win n 26 (tr a (d,11)) (tr a (C,10)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_14_1380 room) (by decide)
  · exact liftBudget (tinyNode107_14_1117 room) (by decide)
  · exact liftBudget (tinyNode107_14_1500 room) (by decide)
  · exact liftBudget (tinyNode107_14_490 room) (by decide)
  · exact liftBudget (tinyNode107_14_569 room) (by decide)
  · exact liftBudget (tinyNode107_14_923 room) (by decide)
  · exact liftBudget (tinyNode107_14_863 room) (by decide)
  · exact liftBudget (tinyNode107_14_927 room) (by decide)
  · exact liftBudget (tinyNode107_14_977 room) (by decide)
  · exact liftBudget (tinyNode107_14_1381 room) (by decide)
  · exact liftBudget (tinyNode107_14_1446 room) (by decide)
  · exact liftBudget (tinyNode107_14_1501 room) (by decide)
  · exact liftBudget (tinyNode107_14_1121 room) (by decide)
  · exact liftBudget (tinyNode107_14_1195 room) (by decide)
  · exact liftBudget (tinyNode107_14_1553 room) (by decide)
  · exact liftBudget (tinyNode107_14_1508 room) (by decide)
  · exact liftBudget (tinyNode107_14_1557 room) (by decide)
  · exact liftBudget (tinyNode107_14_1597 room) (by decide)
  · exact liftBudget (tinyNode107_14_1640 room) (by decide)
  · exact liftBudget (tinyNode107_14_1690 room) (by decide)
  · exact liftBudget (tinyNode107_14_1736 room) (by decide)
  · exact liftBudget (tinyNode107_14_1450 room) (by decide)
  · exact liftBudget (tinyNode107_14_1504 room) (by decide)
  · exact liftBudget (tinyNode107_14_1554 room) (by decide)
  · exact liftBudget (tinyNode107_14_1934 room) (by decide)
  · exact liftBudget (tinyNode107_14_1968 room) (by decide)
  · exact liftBudget (tinyNode107_14_2111 room) (by decide)
  · exact liftBudget (tinyNode107_14_1844 room) (by decide)
  · exact liftBudget (tinyNode107_14_1895 room) (by decide)
  · exact liftBudget (tinyNode107_14_2063 room) (by decide)
  · exact liftBudget (tinyNode107_14_1694 room) (by decide)
  · exact liftBudget (tinyNode107_14_1930 room) (by decide)
  · exact liftBudget (tinyNode107_14_1782 room) (by decide)
  · exact liftBudget (tinyNode107_14_1935 room) (by decide)
  · exact liftBudget (tinyNode107_14_1969 room) (by decide)
  · exact liftBudget (tinyNode107_14_2001 room) (by decide)
  · exact liftBudget (tinyNode107_14_2019 room) (by decide)
  · exact liftBudget (tinyNode107_14_2120 room) (by decide)
  · exact liftBudget (tinyNode107_14_2064 room) (by decide)
  · exact liftBudget (tinyNode107_14_1896 room) (by decide)
  · exact liftBudget (tinyNode107_14_1931 room) (by decide)
  · exact liftBudget (tinyNode107_14_1965 room) (by decide)
  · exact liftBudget (tinyNode107_14_1936 room) (by decide)
  · exact liftBudget (tinyNode107_14_1970 room) (by decide)
  · exact liftBudget (tinyNode107_14_2002 room) (by decide)
  · exact liftBudget (tinyNode107_14_2114 room) (by decide)
  · exact liftBudget (tinyNode107_14_2121 room) (by decide)
  · exact liftBudget (tinyNode107_14_2130 room) (by decide)
  · exact liftBudget (tinyNode107_14_2042 room) (by decide)
  · exact liftBudget (tinyNode107_14_2066 room) (by decide)
  · exact liftBudget (tinyNode107_14_2090 room) (by decide)
  · exact liftBudget (tinyNode107_14_2137 room) (by decide)
  · exact liftBudget (tinyNode107_14_2147 room) (by decide)
  · exact liftBudget (tinyNode107_14_2160 room) (by decide)
  · exact liftBudget (tinyNode107_14_2115 room) (by decide)
  · exact liftBudget (tinyNode107_14_2122 room) (by decide)
  · exact liftBudget (tinyNode107_14_2131 room) (by decide)
  · exact liftBudget (tinyNode107_14_2125 room) (by decide)
  · exact liftBudget (tinyNode107_14_2136 room) (by decide)
  · exact liftBudget (tinyNode107_14_2146 room) (by decide)
  · exact liftBudget (tinyNode107_14_2167 room) (by decide)
  · exact liftBudget (tinyNode107_14_2183 room) (by decide)
  · exact liftBudget (tinyNode107_14_2186 room) (by decide)
  · exact liftBudget (tinyNode107_14_2116 room) (by decide)
  · exact liftBudget (tinyNode107_14_2123 room) (by decide)
  · exact liftBudget (tinyNode107_14_2132 room) (by decide)
  · exact liftBudget (tinyNode107_14_2161 room) (by decide)
  · exact liftBudget (tinyNode107_14_2165 room) (by decide)
  · exact liftBudget (tinyNode107_14_2172 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_2117 room) (by decide)
  · exact liftBudget (tinyNode107_14_2124 room) (by decide)
  · exact liftBudget (tinyNode107_14_2133 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_2187 room) (by decide)
  · exact liftBudget (tinyNode107_14_2188 room) (by decide)
  · exact liftBudget (tinyNode107_14_2191 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_14_2162 room) (by decide)
  · exact liftBudget (tinyNode107_14_2166 room) (by decide)
  · exact liftBudget (tinyNode107_14_2182 room) (by decide)
  · exact liftBudget (tinyNode107_14_2168 room) (by decide)
  · exact liftBudget (tinyNode107_14_2189 room) (by decide)
  · exact liftBudget (tinyNode107_14_2192 room) (by decide)

#print axioms tinyAt107_10
end OMA.S_oeis_a225551.SolUpper107
