import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_48 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+2,s-1) (s,s-4) := by
  have id : lane96_36∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_36 := by simp [room96,lane96_36];omega
  have pay : 2*((s,s-4):P45).2+lane96_36.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_36];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_36,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_49 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+2,s-1) (s+1,s-5) := by
  have id : lane96_38∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_38 := by simp [room96,lane96_38];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_38.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_38];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_38,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_50 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+2,s-1) (s+1,s-4) := by
  have id : lane96_56∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_56 := by simp [room96,lane96_56];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_56.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_56];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_56,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_50

end OMA.S_oeis_a225551.NearWestRecovery
