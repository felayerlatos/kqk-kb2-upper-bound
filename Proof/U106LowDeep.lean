import U106LipCorner3
import U106LipCorner4
import U106LipCorner5
import U106LipCorner6
import U106LipCorner7
import U106LipCorner8

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper91
open EdgeBridge (tr)
set_option maxHeartbeats 11000000

/-- Low roofs are close to both actual sides. The absolute true
corner is used directly; no translation creates a new board edge. -/
theorem oneFileSmallLip106 {n : ℕ} {s v j c : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3) (V : 3≤v ∧ v≤8)
    (J : 0≤j ∧ j≤4) (C : 3≤c ∧ c≤5) :
    Win n (s+v-2).toNat (j,v+1) (c,v) (1,v-1) := by
  have fit : Room91 n 0 ⟨0,18,10⟩ := by simp [Room91];omega
  have vv : v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 := by omega
  have jj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  have cc : c=3 ∨ c=4 ∨ c=5 := by omega
  have w : Win n 12 (v+1,j) (v,c) (v-1,1) := by
    rcases vv with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases jj with rfl|rfl|rfl|rfl|rfl <;> rcases cc with rfl|rfl|rfl
    · simpa [tr] using lipCorner106_3_0_3 fit
    · simpa [tr] using lipCorner106_3_0_4 fit
    · simpa [tr] using lipCorner106_3_0_5 fit
    · simpa [tr] using lipCorner106_3_1_3 fit
    · simpa [tr] using lipCorner106_3_1_4 fit
    · simpa [tr] using lipCorner106_3_1_5 fit
    · simpa [tr] using lipCorner106_3_2_3 fit
    · simpa [tr] using lipCorner106_3_2_4 fit
    · simpa [tr] using lipCorner106_3_2_5 fit
    · simpa [tr] using lipCorner106_3_3_3 fit
    · simpa [tr] using lipCorner106_3_3_4 fit
    · simpa [tr] using lipCorner106_3_3_5 fit
    · simpa [tr] using lipCorner106_3_4_3 fit
    · simpa [tr] using lipCorner106_3_4_4 fit
    · simpa [tr] using lipCorner106_3_4_5 fit
    · simpa [tr] using lipCorner106_4_0_3 fit
    · simpa [tr] using lipCorner106_4_0_4 fit
    · simpa [tr] using lipCorner106_4_0_5 fit
    · simpa [tr] using lipCorner106_4_1_3 fit
    · simpa [tr] using lipCorner106_4_1_4 fit
    · simpa [tr] using lipCorner106_4_1_5 fit
    · simpa [tr] using lipCorner106_4_2_3 fit
    · simpa [tr] using lipCorner106_4_2_4 fit
    · simpa [tr] using lipCorner106_4_2_5 fit
    · simpa [tr] using lipCorner106_4_3_3 fit
    · simpa [tr] using lipCorner106_4_3_4 fit
    · simpa [tr] using lipCorner106_4_3_5 fit
    · simpa [tr] using lipCorner106_4_4_3 fit
    · simpa [tr] using lipCorner106_4_4_4 fit
    · simpa [tr] using lipCorner106_4_4_5 fit
    · simpa [tr] using lipCorner106_5_0_3 fit
    · simpa [tr] using lipCorner106_5_0_4 fit
    · simpa [tr] using lipCorner106_5_0_5 fit
    · simpa [tr] using lipCorner106_5_1_3 fit
    · simpa [tr] using lipCorner106_5_1_4 fit
    · simpa [tr] using lipCorner106_5_1_5 fit
    · simpa [tr] using lipCorner106_5_2_3 fit
    · simpa [tr] using lipCorner106_5_2_4 fit
    · simpa [tr] using lipCorner106_5_2_5 fit
    · simpa [tr] using lipCorner106_5_3_3 fit
    · simpa [tr] using lipCorner106_5_3_4 fit
    · simpa [tr] using lipCorner106_5_3_5 fit
    · simpa [tr] using lipCorner106_5_4_3 fit
    · simpa [tr] using lipCorner106_5_4_4 fit
    · simpa [tr] using lipCorner106_5_4_5 fit
    · simpa [tr] using lipCorner106_6_0_3 fit
    · simpa [tr] using lipCorner106_6_0_4 fit
    · simpa [tr] using lipCorner106_6_0_5 fit
    · simpa [tr] using lipCorner106_6_1_3 fit
    · simpa [tr] using lipCorner106_6_1_4 fit
    · simpa [tr] using lipCorner106_6_1_5 fit
    · simpa [tr] using lipCorner106_6_2_3 fit
    · simpa [tr] using lipCorner106_6_2_4 fit
    · simpa [tr] using lipCorner106_6_2_5 fit
    · simpa [tr] using lipCorner106_6_3_3 fit
    · simpa [tr] using lipCorner106_6_3_4 fit
    · simpa [tr] using lipCorner106_6_3_5 fit
    · simpa [tr] using lipCorner106_6_4_3 fit
    · simpa [tr] using lipCorner106_6_4_4 fit
    · simpa [tr] using lipCorner106_6_4_5 fit
    · simpa [tr] using lipCorner106_7_0_3 fit
    · simpa [tr] using lipCorner106_7_0_4 fit
    · simpa [tr] using lipCorner106_7_0_5 fit
    · simpa [tr] using lipCorner106_7_1_3 fit
    · simpa [tr] using lipCorner106_7_1_4 fit
    · simpa [tr] using lipCorner106_7_1_5 fit
    · simpa [tr] using lipCorner106_7_2_3 fit
    · simpa [tr] using lipCorner106_7_2_4 fit
    · simpa [tr] using lipCorner106_7_2_5 fit
    · simpa [tr] using lipCorner106_7_3_3 fit
    · simpa [tr] using lipCorner106_7_3_4 fit
    · simpa [tr] using lipCorner106_7_3_5 fit
    · simpa [tr] using lipCorner106_7_4_3 fit
    · simpa [tr] using lipCorner106_7_4_4 fit
    · simpa [tr] using lipCorner106_7_4_5 fit
    · simpa [tr] using lipCorner106_8_0_3 fit
    · simpa [tr] using lipCorner106_8_0_4 fit
    · simpa [tr] using lipCorner106_8_0_5 fit
    · simpa [tr] using lipCorner106_8_1_3 fit
    · simpa [tr] using lipCorner106_8_1_4 fit
    · simpa [tr] using lipCorner106_8_1_5 fit
    · simpa [tr] using lipCorner106_8_2_3 fit
    · simpa [tr] using lipCorner106_8_2_4 fit
    · simpa [tr] using lipCorner106_8_2_5 fit
    · simpa [tr] using lipCorner106_8_3_3 fit
    · simpa [tr] using lipCorner106_8_3_4 fit
    · simpa [tr] using lipCorner106_8_3_5 fit
    · simpa [tr] using lipCorner106_8_4_3 fit
    · simpa [tr] using lipCorner106_8_4_4 fit
    · simpa [tr] using lipCorner106_8_4_5 fit
  exact swapWin (liftBudget w (by omega))

#print axioms oneFileSmallLip106
end OMA.S_oeis_a225551.SolUpper106
