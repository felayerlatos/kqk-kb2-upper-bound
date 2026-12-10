import FastNorthData

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def pickNorth (w : P) (p c : ℤ) : FastNorthChoice :=
  let r := northHeads.find? fun r=>decide (r.1=w ∧ r.2.1=p ∧ r.2.2.1=c)
  (r.map fun v=>v.2.2.2).getD (.hold (.leaf false SolUpper111.NAxis111))

def northOrdRows : Bool :=
  ([6,7] : List ℤ).all fun h =>
    ([-2,-1,0,1,2] : List ℤ).all fun j =>
    ([0,1] : List ℤ).all fun dy =>
    ([1,2,3,4,5,6,7,8,9,10] : List ℤ).all fun c =>
      decide (c=1+dy) ||
      checkNorthChoice (j,h+1-dy) (-1-dy) c (2*h-1-2*dy) (pickNorth (j,h+1-dy) (-1-dy) c)

def northSeamRows : Bool :=
  ([-1,0] : List ℤ).all fun j =>
    ([-1,0,1] : List ℤ).all fun dy =>
    ([1,2] : List ℤ).all fun c =>
      decide (c=2+dy) ||
      checkNorthChoice (j,7-dy) (-2-dy) c (11-2*dy) (pickNorth (j,7-dy) (-2-dy) c)

theorem northChecked : northOrdRows=true ∧ northSeamRows=true := by native_decide

theorem northOrdValidate {h j dy c : ℤ}
    (hh : h=6 ∨ h=7) (jj : -2≤j ∧ j≤2) (yy : 0≤dy ∧ dy≤1)
    (cc : 1≤c) (diag : c≠1+dy) :
    checkNorthChoice (j,h+1-dy) (-1-dy) (min c 10) (2*h-1-2*dy)
      (pickNorth (j,h+1-dy) (-1-dy) (min c 10))=true := by
  have H : h∈([6,7]:List ℤ) := by simpa using hh
  have J : j∈([-2,-1,0,1,2]:List ℤ) := by simp;omega
  have Y : dy∈([0,1]:List ℤ) := by simp;omega
  have X : min c 10∈([1,2,3,4,5,6,7,8,9,10]:List ℤ) := by simp;omega
  have E : min c 10≠1+dy := by
    rw [min_def]
    by_cases a : c≤10
    · simpa [a] using diag
    · simp [a];omega
  have V := northChecked.1
  unfold northOrdRows at V
  have Z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp V h H) j J) dy Y) (min c 10) X
  simpa only [decide_eq_false_iff_not.mpr E,Bool.false_or] using Z

theorem northSeamValidate {j dy c : ℤ} (jj : -1≤j ∧ j≤0)
    (yy : -1≤dy ∧ dy≤1) (cc : 1≤c ∧ c≤2) (diag : c≠2+dy) :
    checkNorthChoice (j,7-dy) (-2-dy) (min c 10) (11-2*dy)
      (pickNorth (j,7-dy) (-2-dy) (min c 10))=true := by
  have J : j∈([-1,0]:List ℤ) := by simp;omega
  have Y : dy∈([-1,0,1]:List ℤ) := by simp;omega
  have X : c∈([1,2]:List ℤ) := by simp;omega
  rw [min_eq_left (by omega : c≤10)]
  have V := northChecked.2
  unfold northSeamRows at V
  have Z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp V j J) dy Y) c X
  simpa only [decide_eq_false_iff_not.mpr diag,Bool.false_or] using Z

#print axioms northChecked
end OMA.S_oeis_a225551.NearWestTrial
