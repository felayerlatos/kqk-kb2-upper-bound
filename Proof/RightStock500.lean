import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_51 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s) (s-5,s-4) (s-7,s-3) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-3,s-7) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-3,s-7):P45).2+lane96_541.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-3,s-7)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_52 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-5) (s-9,s-4) := by
  have id : lane96_563∈topBook96.toList := by decide
  have room : room96 n (s-4,s-9) lane96_563 := by simp [room96,lane96_563];omega
  have pay : 2*((s-4,s-9):P45).2+lane96_563.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_563];omega
  have got := topWin96 (z:=(s-4,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_563,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_53 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-5) (s-9,s-2) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-2,s-9) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-2,s-9):P45).2+lane96_529.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-2,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_54 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-5) (s-9,s-1) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-1,s-9) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-1,s-9):P45).2+lane96_571.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-1,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_55 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-5) (s-8,s-3) := by
  have id : lane96_605∈topBook96.toList := by decide
  have room : room96 n (s-3,s-8) lane96_605 := by simp [room96,lane96_605];omega
  have pay : 2*((s-3,s-8):P45).2+lane96_605.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_605];omega
  have got := topWin96 (z:=(s-3,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_605,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_56 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-5) (s-8,s-2) := by
  have id : lane96_535∈topBook96.toList := by decide
  have room : room96 n (s-2,s-8) lane96_535 := by simp [room96,lane96_535];omega
  have pay : 2*((s-2,s-8):P45).2+lane96_535.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_535];omega
  have got := topWin96 (z:=(s-2,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_535,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_57 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-5) (s-8,s-1) := by
  have id : lane96_527∈topBook96.toList := by decide
  have room : room96 n (s-1,s-8) lane96_527 := by simp [room96,lane96_527];omega
  have pay : 2*((s-1,s-8):P45).2+lane96_527.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_527];omega
  have got := topWin96 (z:=(s-1,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_527,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_58 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-4) (s-9,s-3) := by
  have id : lane96_263∈topBook96.toList := by decide
  have room : room96 n (s-3,s-9) lane96_263 := by simp [room96,lane96_263];omega
  have pay : 2*((s-3,s-9):P45).2+lane96_263.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_263];omega
  have got := topWin96 (z:=(s-3,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_263,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_59 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-4) (s-9,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-9) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-9):P45).2+lane96_239.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_60 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-7,s-4) (s-8,s-1) := by
  have id : lane96_259∈topBook96.toList := by decide
  have room : room96 n (s-1,s-8) lane96_259 := by simp [room96,lane96_259];omega
  have pay : 2*((s-1,s-8):P45).2+lane96_259.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_259];omega
  have got := topWin96 (z:=(s-1,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_259,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_61 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-4) (s-9,s-3) := by
  have id : lane96_565∈topBook96.toList := by decide
  have room : room96 n (s-3,s-9) lane96_565 := by simp [room96,lane96_565];omega
  have pay : 2*((s-3,s-9):P45).2+lane96_565.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_565];omega
  have got := topWin96 (z:=(s-3,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_565,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_62 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-4) (s-9,s-2) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-2,s-9) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-2,s-9):P45).2+lane96_561.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-2,s-9)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_63 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-4) (s-8,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-8) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-8):P45).2+lane96_547.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_64 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-4) (s-8,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-8) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-8):P45).2+lane96_537.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_65 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-4) (s-7,s-2) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-2,s-7) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-2,s-7):P45).2+lane96_539.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-2,s-7)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_66 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-4) (s-7,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_543.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_67 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-6,s-3) (s-8,s-2) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-2,s-8) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-2,s-8):P45).2+lane96_243.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-2,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_68 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-7,s+1) (s-5,s-3) (s-7,s-2) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-2,s-7) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-2,s-7):P45).2+lane96_541.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-2,s-7)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_69 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-6,s-1) (s-4,s-5) (s-6,s-4) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-4,s-6) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-4,s-6):P45).2+lane96_541.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-4,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_70 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-6,s) (s-6,s-6) (s-8,s-5) := by
  have id : lane96_563∈topBook96.toList := by decide
  have room : room96 n (s-5,s-8) lane96_563 := by simp [room96,lane96_563];omega
  have pay : 2*((s-5,s-8):P45).2+lane96_563.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_563];omega
  have got := topWin96 (z:=(s-5,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_563,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_71 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-6,s) (s-6,s-6) (s-8,s-3) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-3,s-8) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-3,s-8):P45).2+lane96_529.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-3,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_72 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-6,s) (s-6,s-6) (s-8,s-2) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-2,s-8) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-2,s-8):P45).2+lane96_571.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-2,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_73 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-6,s) (s-6,s-6) (s-8,s-1) := by
  have id : lane96_523∈topBook96.toList := by decide
  have room : room96 n (s-1,s-8) lane96_523 := by simp [room96,lane96_523];omega
  have pay : 2*((s-1,s-8):P45).2+lane96_523.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_523];omega
  have got := topWin96 (z:=(s-1,s-8)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_74 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-6,s) (s-6,s-6) (s-7,s-4) := by
  have id : lane96_605∈topBook96.toList := by decide
  have room : room96 n (s-4,s-7) lane96_605 := by simp [room96,lane96_605];omega
  have pay : 2*((s-4,s-7):P45).2+lane96_605.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_605];omega
  have got := topWin96 (z:=(s-4,s-7)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_605,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_74

end OMA.S_oeis_a225551.NearWestRecovery
