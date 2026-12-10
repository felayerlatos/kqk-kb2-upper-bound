import U107TinyAt3
import U107TinyAt4
import U107TinyAt5
import U107TinyAt6
import U107TinyAt7
import U107TinyAt8
import U107TinyAt9
import U107TinyAt10
import U107Footwork

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper100
open EdgeBridge (tr)
set_option maxHeartbeats 6500000
set_option linter.unnecessarySeqFocus false

/-- The only actual-height shelf needed by the recurrence. Every
entry is checked on its actual North edge and on arbitrary boards
with enough of each true side, not on a cropped chessboard. -/
theorem tinyNorthClosed107 : tinyNorth107 := by
  intro n k r j c f g N cash R S left right box lag lo hi
  have b : r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  have gr : 0≤g ∧ g<r := ⟨box.1.2.2.1,box.2.2.1⟩
  have la : |(j-f)+2-(c-f)|≤1 := by simp [abs_le] at lag ⊢;omega
  have off : g+(c-f)≠r := by
    have b:=box.2.2.2
    omega
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have room : Room91 n f ⟨-11,11,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_3 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-12,12,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_4 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-13,13,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_5 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-14,14,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_6 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-14,14,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_7 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-14,14,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_8 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-14,14,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_9 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega
  · have room : Room91 n f ⟨-14,14,20⟩ := by
      simp [heelWidth107,Room91] at left right ⊢
      omega
    have w := tinyAt107_10 room gr ⟨lo,hi⟩ la off
    convert liftBudget w cash using 1 <;> simp [tr,Prod.ext_iff] <;> omega

theorem lowReceiverClosed107 : lowReceiver107 := lowViaTiny107 tinyNorthClosed107

#print axioms tinyNorthClosed107
#print axioms lowReceiverClosed107
end OMA.S_oeis_a225551.SolUpper107
