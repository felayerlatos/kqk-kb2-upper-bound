import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_68 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-4,s-5) (s-5,s-1) := by
  have id : lane96_527∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_527 := by simp [room96,lane96_527];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_527.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_527];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_527,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_69 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-4,s-4) (s-6,s-3) := by
  have id : lane96_263∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_263 := by simp [room96,lane96_263];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_263.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_263];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_263,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_70 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-4,s-4) (s-6,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_239.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_71 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-4,s-4) (s-5,s-1) := by
  have id : lane96_259∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_259 := by simp [room96,lane96_259];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_259.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_259];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_259,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_72 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-4) (s-6,s-3) := by
  have id : lane96_565∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_565 := by simp [room96,lane96_565];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_565.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_565];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_565,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_73 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-4) (s-6,s-2) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_561.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_74 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-4) (s-5,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_547.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_75 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-4) (s-5,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_537.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_76 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-4) (s-4,s-2) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_539.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_77 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-4) (s-4,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_543.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_78 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-3) (s-5,s-2) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_243.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_79 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-2) (s-6,s-1) := by
  have id : lane96_229∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_229 := by simp [room96,lane96_229];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_229.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_229];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_229,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_80 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-2) (s-6,s) := by
  have id : lane96_227∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_227 := by simp [room96,lane96_227];omega
  have pay : 2*((s,s-6):P45).2+lane96_227.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_227];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_81 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-3,s-6) (s-5,s-3) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_529.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_82 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-3,s-6) (s-5,s-2) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_571.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_83 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-3,s-6) (s-4,s-4) := by
  have id : lane96_605∈topBook96.toList := by decide
  have room : room96 n (s-4,s-4) lane96_605 := by simp [room96,lane96_605];omega
  have pay : 2*((s-4,s-4):P45).2+lane96_605.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_605];omega
  have got := topWin96 (z:=(s-4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_605,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_84 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-3,s-6) (s-4,s-2) := by
  have id : lane96_527∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_527 := by simp [room96,lane96_527];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_527.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_527];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_527,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_85 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-5) (s-5,s-4) := by
  have id : lane96_565∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_565 := by simp [room96,lane96_565];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_565.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_565];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_565,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_86 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-5) (s-5,s-3) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_561.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_87 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-5) (s-4,s-4) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-4,s-4) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-4,s-4):P45).2+lane96_547.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_88 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-5) (s-4,s-2) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_537.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_89 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-5) (s-3,s-3) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_539.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_90 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-5) (s-3,s-2) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_543.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_91 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-3) (s-5,s-2) := by
  have id : lane96_229∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_229 := by simp [room96,lane96_229];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_229.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_229];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_229,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_91

end OMA.S_oeis_a225551.NearWestRecovery
