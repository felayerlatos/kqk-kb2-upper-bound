import Landing
import Pursuit
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun
open EdgeBridge (offset tr up After)
open private quiet from SquareRoutes
open private swapWhite from RunLib
set_option maxHeartbeats 1000000
local macro "coord" : tactic => `(tactic| (simp [Prod.ext_iff,abs_le,OnBoard,KAdj] <;> omega))

private theorem horizontal {n : ℕ} {s v i j f g : ℤ} (sp : Space f g n)
    (left : f ≤ s) (height : g<v ∧ j<v ∧ v<n) :
    WMove n (i,j) (s,v) (f,g) (i,j) (f-1,v) := by
  unfold Space at sp
  right;refine ⟨rfl,by coord,by coord,by coord,(-1,0),by decide,(s-(f-1)).toNat,by omega,by coord,?_⟩
  intro k _ _;coord

private theorem finishRow {n k : ℕ} {s v i j f g : ℤ}
    (sp : Space f g n) (left : f ≤ s) (room : v<n)
    (hv : 2 ≤ v-g ∧ v-g ≤ 4) (hh : 5 ≤ v-j ∧ v-j ≤ 6)
    (hu : 0 ≤ i-f ∧ i-f ≤ 4) (wf : j-g ≤ -2 ∨ 2 ≤ i-f) (budget : 3*f+7 ≤ k) :
    Win n k (i,j) (s,v) (f,g) := by
  have h := allPosts (v:=v-g) (h:=v-j) (u:=i-f) hv hh hu (by omega) sp
  have hp : After n (3*f+6).toNat (j,i) (v,f-1) (g,f) := by
    convert h using 1 <;> simp [offset,tr,up,Prod.ext_iff];omega
  have wm := swapWhite (horizontal sp left (by omega : g<v ∧ j<v ∧ v<n) (i:=i))
  have win : Win n ((3*f+6).toNat+1) (j,i) (v,s) (g,f) :=
    ⟨_,_,wm,hp⟩
  have back := swapWin win
  exact liftBudget back (by unfold Space at sp;omega)

theorem snap {s L : ℤ} {n : ℕ} (k : ℕ) (i j x y : ℤ) (xmin : 21 ≤ x) (xmax : x < s)
    (top : y+3<n) (diag : x+22 ≤ y) (farEdge : x+y+23 ≤ n) (lo : 2 ≤ y-j)
    (hi : y-j ≤ 3) (il : 1 ≤ i-x) (ir : i-x ≤ 3) (inBox : y<L) (lon : L<n) (son : s<n)
    (budget : 3*s+5 ≤ k) : Win n k (i,j) (s,L) (x,y) := by
  by_cases same : L=y+3
  · subst L;apply finishRow (by unfold Space;omega) <;> omega
  have wm : WMove n (i,j) (s,L) (x,y) (i,j) (s,y+3) := by
    right;refine ⟨rfl,by coord,by coord,by coord,?_⟩
    by_cases low : L<y+3
    · refine ⟨(0,1),by decide,(y+3-L).toNat,by omega,by coord,?_⟩
      intro l _ _;coord
    · refine ⟨(0,-1),by decide,(L-(y+3)).toNat,by omega,by coord,?_⟩
      intro l _ _;coord
  have live : ∃ z,BMove n (i,j) (s,y+3) (x,y) z := by
    by_cases a : s-x=2
    · exact ⟨(x+1,y),quiet (by coord) (by coord) (by coord) (by coord)⟩
    · exact ⟨(x-1,y),quiet (by coord) (by coord) (by coord) (by coord)⟩
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,wm,Or.inr live,?_⟩
    rintro ⟨f,g⟩ bm
    have adj := bm.2.1
    have near := bm.2.2.2.1
    have diff := bm.2.2.1
    simp [KAdj,Prod.ext_iff,abs_le] at adj near diff
    have fs : f≠s := by
      rintro rfl
      have safe := bm.2.2.2.2.resolve_left (by coord)
      apply safe
      refine ⟨(0,-1),by decide,(y+3-g).toNat,by omega,by coord,?_⟩
      intro l _ _;coord
    exact ⟨by coord,finishRow (by unfold Space;omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)⟩
end OMA.S_oeis_a225551.SkewPursuit