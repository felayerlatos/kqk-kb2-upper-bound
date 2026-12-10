import SixthWideNearBand
import SixthWideNearDeep
import RightSmallWest
import RightSixBook

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial NearWestRecovery
set_option maxHeartbeats 27000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem wideFiveLow75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (W : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (B : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y) (X : 1≤x)
    (H : (t:ℤ)-2-y≤4)
    (cases_ : 11≤(t:ℤ)+3-x ∨ ((t:ℤ)+3-x≤9 ∧ closeCovered ((t:ℤ)-2-y) (i-x) ((t:ℤ)+3-x))) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y) := by
  let h := (t:ℤ)-2-y
  let j := i-x
  let c := (t:ℤ)+3-x
  have H1 : 1≤h := by have a:=B.2.2.1;dsimp [h];omega
  have C1 : 1≤c := by have a:=B.2.1;dsimp [c];omega
  have nd : c≠h := by have a:=B.2.2.2;dsimp [h,c];omega
  have bBoard : 75≤board98 t := by simp [board98];omega
  have cb : 2*t-5≤board98 t-3 := by simp [board98];omega
  by_cases small : x≤15
  · have w := trueWestSmallPay (n:=board98 t) (k:=2*t-5) (x:=x) (y:=y) (h:=h) (j:=j) (c:=c)
      bBoard ⟨X,small⟩ (by simp [board98];omega) ⟨H1,H⟩ (by dsimp [j];omega)
      (by have z:=W.1;dsimp [j];omega) (by dsimp [c];omega) (by omega) cb
    convert w using 1 <;> simp [shift110,zero110,h,j,c,Prod.ext_iff] <;> omega
  by_cases far : 11≤c
  · have a := mixedDeepEnough (n:=board98 t) (k:=2*t-5) (x:=x) (y:=y) (h:=h) (j:=j) (c:=c)
      bBoard (by simp [board98];dsimp [c,h] at *;omega) ⟨H1,H⟩ (by dsimp [j];omega) (by omega)
      (by dsimp [h];omega) (by dsimp [c] at far;omega) cb
    convert a using 1 <;> simp [shift110,zero110,h,j,c,Prod.ext_iff] <;> omega
  have C : c≤9 ∧ closeCovered h j c := cases_.resolve_left far
  have a := rightClosePay (n:=board98 t) (k:=2*t-5) (x:=x) (y:=y) (h:=h) (j:=j) (c:=c)
    bBoard (by simp [board98];dsimp [c,h] at *;omega) (by dsimp [j];omega)
    ⟨H1,H⟩ ⟨C1,C.1⟩ nd C.2 (by dsimp [h];omega) cb
  convert a using 1 <;> simp [shift110,zero110,h,j,c,Prod.ext_iff] <;> omega

theorem wideFiveRoof75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (lo : x-2≤i) (hi : i≤x+1) (B : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y)
    (X : 16≤x) (H : (t:ℤ)-2-y=5 ∨ (t:ℤ)-2-y=6) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y) := by
  let h := (t:ℤ)-2-y
  let j := i-x
  let c := (t:ℤ)+3-x
  have C1 : 1≤c := by have a:=B.2.1;dsimp [c];omega
  have nd : c≠h := by have a:=B.2.2.2;dsimp [h,c];omega
  have j1 : -2≤j ∧ j≤1 := by dsimp [j];omega
  have cb : 2*t-5≤board98 t-3 := by simp [board98];omega
  have Hr : h=5 ∨ h=6 := H
  have bBoard : 75≤board98 t := by simp [board98];omega
  by_cases narrow : h=5 ∨ h=6 ∧ c<10
  · have a := roofApply (n:=board98 t) (k:=2*t-5) (x:=x) (y:=y) (h:=h) (j:=j) (c:=c)
      bBoard (by simp [board98];dsimp [c,h] at *;omega) j1 narrow C1 nd cb (by dsimp [h];omega)
    convert a using 1 <;> simp [shift110,zero110,h,j,c,Prod.ext_iff] <;> omega
  have C : 10≤c := by omega
  have R : h=6 := by omega
  have a := rightSixFar (n:=board98 t) (k:=2*t-5) (x:=x) (y:=y) (j:=j) (c:=c)
    bBoard (by simp [board98];dsimp [c,h] at *;omega) j1 C (by dsimp [h] at R;omega) cb
  convert a using 1 <;> simp [shift110,zero110,h,j,c,R,Prod.ext_iff] <;> omega

#print axioms wideFiveLow75
#print axioms wideFiveRoof75
end OMA.S_oeis_a225551.SixthRecovery
