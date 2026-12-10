import U106ThinCorner0
import U106ThinCorner1
import U106ThinCorner2
import U106ThinCorner3
import U106ThinShore
import U106Thin

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper100 SolUpper103 SolUpper105
open EdgeBridge (After tr)
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false

/-- Once the king is close, both already parked and newly recut
configurations land inside seven turns. The x=0..3 case uses the true
corner, not the left edge of a translated proof window. -/
theorem thinReady106 {n : ℕ} {i x y : ℤ}
    (room : 0≤x ∧ x+8<n ∧ 11<n) (i0 : 0≤i)
    (lag : |i-x|≤1) (Y : y=0 ∨ y=1) :
    Win n 7 (i,3) (x+3,2) (x,y) ∧ After n 6 (i,3) (x+3,2) (x,y) := by
  have D : i=x-1 ∨ i=x ∨ i=x+1 := by simp [abs_le] at lag;omega
  by_cases C : 4≤x
  · have fit : Room91 n x ⟨-4,8,8⟩ := by simp [Room91];omega
    rcases D with rfl|rfl|rfl <;> rcases Y with rfl|rfl
    · simpa [tr,sub_eq_add_neg] using thinReady106_S_0_0 fit
    · simpa [tr,sub_eq_add_neg] using thinReady106_S_0_1 fit
    · simpa [tr,sub_eq_add_neg] using thinReady106_S_1_0 fit
    · simpa [tr,sub_eq_add_neg] using thinReady106_S_1_1 fit
    · simpa [tr,sub_eq_add_neg] using thinReady106_S_2_0 fit
    · simpa [tr,sub_eq_add_neg] using thinReady106_S_2_1 fit

  · have fit : Room91 n 0 ⟨0,11,8⟩ := by simp [Room91];omega
    have X : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
    rcases X with rfl|rfl|rfl|rfl <;> rcases D with rfl|rfl|rfl <;> rcases Y with rfl|rfl
    · omega
    · omega
    · simpa [tr] using thinReady106_C0_1_0 fit
    · simpa [tr] using thinReady106_C0_1_1 fit
    · simpa [tr] using thinReady106_C0_2_0 fit
    · simpa [tr] using thinReady106_C0_2_1 fit
    · simpa [tr] using thinReady106_C1_0_0 fit
    · simpa [tr] using thinReady106_C1_0_1 fit
    · simpa [tr] using thinReady106_C1_1_0 fit
    · simpa [tr] using thinReady106_C1_1_1 fit
    · simpa [tr] using thinReady106_C1_2_0 fit
    · simpa [tr] using thinReady106_C1_2_1 fit
    · simpa [tr] using thinReady106_C2_0_0 fit
    · simpa [tr] using thinReady106_C2_0_1 fit
    · simpa [tr] using thinReady106_C2_1_0 fit
    · simpa [tr] using thinReady106_C2_1_1 fit
    · simpa [tr] using thinReady106_C2_2_0 fit
    · simpa [tr] using thinReady106_C2_2_1 fit
    · simpa [tr] using thinReady106_C3_0_0 fit
    · simpa [tr] using thinReady106_C3_0_1 fit
    · simpa [tr] using thinReady106_C3_1_0 fit
    · simpa [tr] using thinReady106_C3_1_1 fit
    · simpa [tr] using thinReady106_C3_2_0 fit
    · simpa [tr] using thinReady106_C3_2_1 fit

theorem oneFileFar106 {n : ℕ} {s v j c g : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3)
    (V : 3≤v ∧ v≤s-1) (J : 0≤j ∧ j≤4) (C : 3≤c ∧ c<(n:ℤ))
    (G : 0≤g ∧ g≤v-2) :
    Win n (s+v-2).toNat (j,v+1) (c,v) (1,g) := by
  have w := thinWestFar106 (n:=n) (k:=7) (v:=v) (j:=j) (c:=c) (g:=g)
    (by omega) J G (by
      intro i x y wo near band
      have X := band.1.1
      have X' := band.2.1
      have Y : y=0 ∨ y=1 := by
        have a := band.1.2.2.1
        have b := band.2.2.1
        omega
      have arr := thinReady106 (n:=n) (by omega) wo.1 near Y
      by_cases fixed : v=x+3
      · simpa only [fixed] using arr.1
      · have ym := band.2.2.1
        have W := slideRank103 (n:=n) (i:=i) (h:=3) (u:=v) (v:=2) (z:=x+3) (x:=x) (y:=y)
          (by simp [OnBoard];omega) (by omega) ym fixed
        exact ⟨_,_,W,arr.2⟩)
  exact liftBudget w (by omega)

#print axioms thinReady106
#print axioms oneFileFar106
end OMA.S_oeis_a225551.SolUpper106
