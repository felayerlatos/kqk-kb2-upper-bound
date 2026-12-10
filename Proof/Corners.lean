import Case13R11
import Case15R11
import Case15R12
import Mirror
import Case14R11
import Case14R12
import Case17R12
namespace OMA.S_oeis_a225551.NarrowHandoff
open KnightRun
theorem width_two {n c : ℕ} (width : n=c+2) (room : 9 ≤ n) :
    Win n 10 ((c:ℤ)-2,(c:ℤ)+1) (c,c) ((c:ℤ)-2,(c:ℤ)-1) := by
  convert rotateWin (Case13R11.result (n:=n) (by omega)) using 1 <;> simp [rot,Prod.ext_iff] <;> omega

theorem width_four {n c r : ℕ} (width : n=c+4) (room : 11 ≤ n) (height : r=c ∨ r=c+1) :
    Win n 13 ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  rcases height with h|h
  · convert rotateWin (Case15R11.result (n:=n) (by omega)) using 1 <;> simp [rot,Prod.ext_iff] <;> omega
  · convert rotateWin (Case15R12.result (n:=n) (by omega)) using 1 <;> simp [rot,Prod.ext_iff] <;> omega

theorem min_width {n c r : ℕ} (width : n=c+3) (room : 9 ≤ n) (height : r=c ∨ r=c+1) :
    Win n 11 ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  rcases height with h|h
  · convert rotateWin (Case14R11.result (n:=n) (by omega)) using 1 <;> simp [rot,Prod.ext_iff] <;> omega
  · convert rotateWin (Case14R12.result (n:=n) (by omega)) using 1 <;> simp [rot,Prod.ext_iff] <;> omega
theorem width_six_late {n c : ℕ} (width : n=c+6) (room : 17 ≤ n) :
    Win n 16 ((c:ℤ)-2,(c:ℤ)+2) (c,c+1) ((c:ℤ)-2,c) := by
  convert rotateWin (Case17R12.result (n:=n) (by omega)) using 1 <;> simp [rot,Prod.ext_iff] <;> omega
theorem requested_17 : Win 17 32 (9,13) (11,12) (9,11) := by
  exact liftBudget (width_six_late (n:=17) (c:=11) rfl (by decide)) (by decide)
#print axioms min_width
#print axioms requested_17
end OMA.S_oeis_a225551.NarrowHandoff
