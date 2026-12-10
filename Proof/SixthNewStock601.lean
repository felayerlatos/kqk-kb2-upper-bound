import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_24 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-5) := by
  have id : lane104_797∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_797 := by simp [room96,lane104_797];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_797.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_797];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_797,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_25 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-1,s-6) := by
  have id : lane104_48∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_48 := by simp [room96,lane104_48];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_48.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_48];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_48,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_26 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-5) := by
  have id : lane104_1027∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_1027 := by simp [room96,lane104_1027];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_1027.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1027];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1027,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_27 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-4) := by
  have id : lane104_1029∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_1029 := by simp [room96,lane104_1029];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_1029.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1029];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1029,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_28 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s,s-5) := by
  have id : lane104_52∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_52 := by simp [room96,lane104_52];omega
  have pay : 2*((s,s-5):P45).2+lane104_52.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_52];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_52,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_28

end OMA.S_oeis_a225551.NearWestRecovery
