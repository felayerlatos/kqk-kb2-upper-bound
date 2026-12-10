import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_577 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s-2) (s,s-3) := by
  have id : lane104_68∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_68 := by simp [room96,lane104_68];omega
  have pay : 2*((s,s-3):P45).2+lane104_68.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_68];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_68,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_578 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s-2) (s+1,s-4) := by
  have id : lane104_1008∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_1008 := by simp [room96,lane104_1008];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_1008.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_1008];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1008,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_579 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s-1,s-4) := by
  have id : lane104_57∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_57 := by simp [room96,lane104_57];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_57.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_57];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_57,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_580 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s,s-4) := by
  have id : lane104_542∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_542 := by simp [room96,lane104_542];omega
  have pay : 2*((s,s-4):P45).2+lane104_542.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_542];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_542,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_581 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s,s-3) := by
  have id : lane104_544∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_544 := by simp [room96,lane104_544];omega
  have pay : 2*((s,s-3):P45).2+lane104_544.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_544];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_544,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_582 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s+1,s-4) := by
  have id : lane104_232∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_232 := by simp [room96,lane104_232];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_232.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_232];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_232,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_583 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s+1,s-3) := by
  have id : lane104_596∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_596 := by simp [room96,lane104_596];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_596.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_596];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_596,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_584 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-4,s-2) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_429.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_585 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-4,s) := by
  have id : lane104_115∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_115 := by simp [room96,lane104_115];omega
  have pay : 2*((s,s-4):P45).2+lane104_115.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_115];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_586 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-3,s) := by
  have id : lane104_165∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_165 := by simp [room96,lane104_165];omega
  have pay : 2*((s,s-3):P45).2+lane104_165.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_165];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_586

end OMA.S_oeis_a225551.NearWestRecovery
