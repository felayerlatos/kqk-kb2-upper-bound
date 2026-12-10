import U107Lip1
import U107Lip2
import U107Lip3
import U107Lip4
import U107Lip5
import U107Lip6
import U107Lip7

import U107Cycle

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper100 SolUpper102
set_option maxHeartbeats 10500000
set_option linter.unnecessarySeqFocus false

/-- All permitted shallow-relative replies at actual depth at least
ten. The relation |j+2-c|≤1 removes the spurious king/queen lags
that cannot arise from the final canonical recut. -/
theorem highLip107 {n k : ℕ} {r j c f g : ℤ}
    (bank : bank107 0 n k r j f) (sw : sw100 n c r f g)
    (aligned : |j+2-c|≤1) (near : 1≤c-f ∧ c-f≤3)
    (height : 10≤g) (lip : ¬ deepEnough107 r g) :
    Win n k (j,r+1) (c,r) (f,g) := by
  rcases bank with ⟨N,R,H,T,C,j0,f0,j1,f1⟩
  have off := sw.2.2.2
  have high := sw.2.2.1
  have a : max 3 (g+2)=g+2 := max_eq_right (by omega)
  unfold deepEnough107 at lip
  rw [a] at lip
  have fit : bridgeFit102 n k (f,g) 10 14 14 36 := by
    have ml : 2≤lag107 j f := lagNonneg107
    simp [bridgeFit102]
    omega
  have E : r=g+1 ∨ r=g+2 ∨ r=g+3 ∨ r=g+4 ∨ r=g+5 ∨ r=g+6 ∨ r=g+7 := by omega
  have Q : c=f+1 ∨ c=f+2 ∨ c=f+3 := by omega
  have J : j=c-3 ∨ j=c-2 ∨ j=c-1 := by simp [abs_le] at aligned;omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases Q with rfl|rfl|rfl <;> rcases J with rfl|rfl|rfl
  · omega
  · omega
  · omega
  · convert lipHub107_1_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_1_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_1_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_1_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_1_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_1_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_2_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_2_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_2_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · omega
  · omega
  · omega
  · convert lipHub107_2_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_2_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_2_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_3_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_3_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_3_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_3_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_3_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_3_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · omega
  · omega
  · omega
  · convert lipHub107_4_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_4_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_5_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_6_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_1_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_2_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_3_1 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_2_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_3_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_4_2 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_3_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_4_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  · convert lipHub107_7_5_3 fit using 1 <;> simp [add45,Prod.ext_iff] <;> omega

#print axioms highLip107
end OMA.S_oeis_a225551.SolUpper107
