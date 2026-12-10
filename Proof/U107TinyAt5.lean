import U107TinyData13_00
import U107TinyData13_01
import U91Base

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyAt107_5 {n : ℕ} {a d C g : ℤ}
    (room : Room91 n a ⟨-13,13,20⟩)
    (G : 0≤g ∧ g<5) (Q : 1≤C ∧ C≤3)
    (J : |d+2-C|≤1) (off : g+C≠5) :
    Win n 26 (tr a (d,6)) (tr a (C,5)) (tr a (0,g)) := by
  have z : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 := by omega
  have qq : C=1 ∨ C=2 ∨ C=3 := by omega
  have j : d=C-3 ∨ d=C-2 ∨ d=C-1 := by simp [abs_le] at J;omega
  rcases z with rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl
  · exact liftBudget (tinyNode107_13_26 room) (by decide)
  · exact liftBudget (tinyNode107_13_27 room) (by decide)
  · exact liftBudget (tinyNode107_13_16 room) (by decide)
  · exact liftBudget (tinyNode107_13_29 room) (by decide)
  · exact liftBudget (tinyNode107_13_18 room) (by decide)
  · exact liftBudget (tinyNode107_13_22 room) (by decide)
  · exact liftBudget (tinyNode107_13_19 room) (by decide)
  · exact liftBudget (tinyNode107_13_37 room) (by decide)
  · exact liftBudget (tinyNode107_13_38 room) (by decide)
  · exact liftBudget (tinyNode107_13_40 room) (by decide)
  · exact liftBudget (tinyNode107_13_43 room) (by decide)
  · exact liftBudget (tinyNode107_13_51 room) (by decide)
  · exact liftBudget (tinyNode107_13_48 room) (by decide)
  · exact liftBudget (tinyNode107_13_53 room) (by decide)
  · exact liftBudget (tinyNode107_13_55 room) (by decide)
  · exact liftBudget (tinyNode107_13_62 room) (by decide)
  · exact liftBudget (tinyNode107_13_67 room) (by decide)
  · exact liftBudget (tinyNode107_13_68 room) (by decide)
  · exact liftBudget (tinyNode107_13_41 room) (by decide)
  · exact liftBudget (tinyNode107_13_44 room) (by decide)
  · exact liftBudget (tinyNode107_13_69 room) (by decide)
  · exact liftBudget (tinyNode107_13_56 room) (by decide)
  · exact liftBudget (tinyNode107_13_60 room) (by decide)
  · exact liftBudget (tinyNode107_13_66 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_13_42 room) (by decide)
  · exact liftBudget (tinyNode107_13_45 room) (by decide)
  · exact liftBudget (tinyNode107_13_52 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_13_63 room) (by decide)
  · exact liftBudget (tinyNode107_13_71 room) (by decide)
  · exact liftBudget (tinyNode107_13_73 room) (by decide)
  · omega
  · omega
  · omega
  · exact liftBudget (tinyNode107_13_57 room) (by decide)
  · exact liftBudget (tinyNode107_13_61 room) (by decide)
  · exact liftBudget (tinyNode107_13_70 room) (by decide)
  · exact liftBudget (tinyNode107_13_64 room) (by decide)
  · exact liftBudget (tinyNode107_13_72 room) (by decide)
  · exact liftBudget (tinyNode107_13_74 room) (by decide)

#print axioms tinyAt107_5
end OMA.S_oeis_a225551.SolUpper107
