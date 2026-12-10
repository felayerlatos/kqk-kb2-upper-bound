import FastNorthChunkA
import FastNorthChunkB
import FastNorthChunkC
import FastNorthChunkD
import FastNorthChunkE
import FastNorthChunkF
import FastNorthChunkG
import FastNorthChunkH
import FastNorthChunkI
import FastNorthChunkJ

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def pickDeepNorth (w : P) (p c : ℤ) : FastNorthChoice :=
  selectDeep w p c

def supportedDeep : List P := [(5,-3),(5,-2),(5,-1),(6,-3),(6,-2),(6,-1),(7,-3),(7,-2),(7,-1),(8,-1)]

def deepNorthChecked : Bool := supportedDeep.all fun g=>deepNorthSlice g.1 g.2

theorem deepNorthPacked : deepNorthChecked=true := by
  simp [deepNorthChecked,supportedDeep,deepSliceA,deepSliceB,deepSliceC,deepSliceD,deepSliceE,deepSliceF,deepSliceG,deepSliceH,deepSliceI,deepSliceJ]

theorem deepNorthValidate {j g p c : ℤ} (gg : 5≤g ∧ g≤8) (jj : -4≤j ∧ j≤4)
    (py : -3≤p ∧ p≤-1) (cc : 1≤c) (diag : c≠-p) (upper : g=8 → p=-1) :
    checkNorthChoice (j,g) p (min c 10) (2*g-2)
      (pickDeepNorth (j,g) p (min c 10))=true := by
  have G : g∈([5,6,7,8]:List ℤ) := by simp;omega
  have J : j∈([-4,-3,-2,-1,0,1,2,3,4]:List ℤ) := by simp;omega
  have Y : p∈([-3,-2,-1]:List ℤ) := by simp;omega
  have X : min c 10∈([1,2,3,4,5,6,7,8,9,10]:List ℤ) := by simp;omega
  have d : min c 10≠-p := by
    rw [min_def]
    by_cases a : c≤10
    · simpa [a] using diag
    · simp [a];omega
  have GP : (g,p)∈supportedDeep := by simp [supportedDeep];omega
  have Z := List.all_eq_true.mp deepNorthPacked (g,p) GP
  change deepNorthSlice g p=true at Z
  unfold deepNorthSlice at Z
  have C := List.all_eq_true.mp (List.all_eq_true.mp Z j J) (min c 10) X
  simpa [pickDeepNorth,d] using C


theorem deepNorthApply {n k : ℕ} {x y j g p c : ℤ} (room : modRoom n 8 x y)
    (gg : 5≤g ∧ g≤8) (jj : -4≤j ∧ j≤4)
    (py : -3≤p ∧ p≤-1) (cc : 1≤c) (diag : c≠-p) (upper : g=8 → p=-1)
    (time : 8≤k) (cap : k≤n-3) (cash : 2*(y+g)-2≤(k:ℤ)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  exact northChoiceSound room (by dsimp;omega) py time cap (by omega)
    (deepNorthValidate gg jj py cc diag upper)

#print axioms deepNorthPacked
#print axioms deepNorthApply
end OMA.S_oeis_a225551.NearWestTrial
