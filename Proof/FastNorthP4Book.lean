import FastNorthP4Packed

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def pickP4 (j g c : ℤ) : NorthPlan 7 :=
  packedP4Plan j g c

def p4Check : Bool :=
  ([6,7] : List ℤ).all fun g =>
    ([-3,-2,-1,0,1,2,3] : List ℤ).all fun j =>
    ([1,2,3] : List ℤ).all fun c =>
      modAudit 7 (2*g-2) (j,g) (c,-4) (pickP4 j g c)

theorem p4Packed : p4Check=true := by native_decide

theorem p4Audit {j g c : ℤ} (gg : 6≤g ∧ g≤7) (jj : |j|≤3) (cc : 1≤c ∧ c≤3) :
    modAudit 7 (2*g-2) (j,g) (c,-4) (pickP4 j g c)=true := by
  have G : g∈([6,7]:List ℤ) := by simp;omega
  have J : j∈([-3,-2,-1,0,1,2,3]:List ℤ) := by simp only [abs_le] at jj;simp;omega
  have C : c∈([1,2,3]:List ℤ) := by simp;omega
  have V := p4Packed
  unfold p4Check at V
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp V g G) j J) c C

theorem p4Apply {n k : ℕ} {x y j g c : ℤ}
    (room : modRoom n 7 x y) (gg : 6≤g ∧ g≤7) (jj : |j|≤3) (cc : 1≤c ∧ c≤3)
    (time : 7≤k) (cap : k≤n-3) (cash : 2*(y+g)-2≤(k:ℤ)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,-4)) (shift110 x y zero110) := by
  exact modPlanSound 7 room time cap (by omega) (p4Audit gg jj cc)

#print axioms p4Packed
#print axioms p4Apply
end OMA.S_oeis_a225551.NearWestTrial
