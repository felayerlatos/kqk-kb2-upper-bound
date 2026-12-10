import U106Shore11
import U106Shore12
import U106Shore13
import U106Shore14
import U106Shore15
import U106Shore16
import U106Shore17
import U106Shore18
import U106Shore21
import U106Shore22
import U106Shore23
import U106Shore24
import U106Shore25
import U106Shore26
import U106Shore27
import U106Shore28

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper91
open EdgeBridge (After tr)
set_option maxHeartbeats 14500000
set_option linter.unnecessarySeqFocus false

/-- Long move on the transposed actual West side. Depth 1–8 is
the low strip that the previous route book excluded by its height
guard; the receiving position is free to drift along the true edge. -/
theorem highShore106 {n : ℕ} {s r x d : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3) (R : r=1 ∨ r=2) (X : 1≤x ∧ x≤8) (D : -1≤d ∧ d≤1) :
    Win n (2*s).toNat (x+d,s+1) (s+3,s) (x,s-r) := by
  have fit : Room91 n s ⟨-12,13,15⟩ := by simp [Room91];omega
  have mv : WMove n (s+1,x+d) (s,s+3) (s-r,x) (s+1,x+d) (s,x+2) := by
    right
    refine ⟨rfl,by simp [OnBoard] <;> omega,by simp,by simp [Prod.ext_iff] <;> omega,
      (0,-1),by decide,(s+1-x).toNat,by omega,by simp [Prod.ext_iff] <;> omega,?_⟩
    intro j lo hi E
    simp [Prod.ext_iff] at E
    omega
  have xx : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by omega
  have dd : d=-1 ∨ d=0 ∨ d=1 := by omega
  have after : After n 27 (s+1,x+d) (s,x+2) (s-r,x) := by
    rcases R with rfl|rfl <;> rcases xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases dd with rfl|rfl|rfl
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_1_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_1_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_1_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_2_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_2_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_2_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_3_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_3_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_3_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_4_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_4_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_4_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_5_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_5_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_5_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_6_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_6_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_6_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_7_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_7_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_7_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_8_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_8_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_1_8_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_1_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_1_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_1_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_2_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_2_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_2_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_3_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_3_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_3_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_4_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_4_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_4_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_5_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_5_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_5_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_6_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_6_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_6_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_7_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_7_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_7_2 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_8_0 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_8_1 fit
    · simpa [tr,sub_eq_add_neg] using underWesternRoof106_2_8_2 fit
  have W : Win n 28 (s+1,x+d) (s,s+3) (s-r,x) := ⟨_,_,mv,after⟩
  exact swapWin (liftBudget W (l:=(2*s).toNat) (by omega))

#print axioms highShore106
end OMA.S_oeis_a225551.SolUpper106
