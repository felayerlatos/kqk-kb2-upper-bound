import U106Flank10
import U106Flank11
import U106Flank12
import U106Flank13
import U106Flank14
import U106Flank15
import U106Flank16
import U106Flank20
import U106Flank21
import U106Flank22
import U106Flank23
import U106Flank24
import U106Flank25
import U106Flank26

import U106Root

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper102 SolUpper105
set_option maxHeartbeats 10000000
set_option linter.unnecessarySeqFocus false

/-- Genuine North flank: the queen position is relative, the side
reserves and depth are distances to actual edges. -/
theorem northFlank106 {n k : ℕ} {j c f g v : ℤ}
    (fit : bridgeFit102 n k (f,g) 9 9 10 14)
    (lag : |j-f|≤3) (sep : 1≤c-f ∧ c-f≤4) (lip : v=g+1 ∨ v=g+2) :
    Win n k (j,v+1) (c,v) (f,g) := by
  have J : j=f-3 ∨ j=f-2 ∨ j=f-1 ∨ j=f ∨ j=f+1 ∨ j=f+2 ∨ j=f+3 := by
    simp [abs_le] at lag
    omega
  have C : c=f+1 ∨ c=f+2 ∨ c=f+3 ∨ c=f+4 := by omega
  rcases lip with rfl|rfl <;> rcases J with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases C with rfl|rfl|rfl|rfl
  · convert northHub106_1_0_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_0_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_0_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_0_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_1_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_1_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_1_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_2_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_2_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_3_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_4_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_4_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_5_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_5_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_5_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_6_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_6_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_6_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_1_6_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_0_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_0_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_0_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_0_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_1_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_1_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_1_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_2_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_2_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_3_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_4_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_4_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_5_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_5_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_5_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_6_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_6_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_6_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert northHub106_2_6_4 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega

theorem northFlankFromDeep106 {n : ℕ} {s v j c f g : ℤ}
    (board : 14≤s ∧ (n:ℤ)=2*s+3) (V : 3≤v ∧ v≤s-14)
    (near : |j-f|≤3) (sep : 1≤c-f ∧ c-f≤4)
    (g0 : 9≤g ∧ v-2≤g ∧ g<v)
    (margins : 9≤f-g ∧ 10≤(n:ℤ)-1-f-g) :
    Win n (s+v-2).toNat (j,v+1) (c,v) (f,g) := by
  have fit : bridgeFit102 n (s+v-2).toNat (f,g) 9 9 10 14 := by
    simp [bridgeFit102]
    omega
  exact northFlank106 fit near sep (by omega)

#print axioms northFlank106
#print axioms northFlankFromDeep106
end OMA.S_oeis_a225551.SolUpper106
