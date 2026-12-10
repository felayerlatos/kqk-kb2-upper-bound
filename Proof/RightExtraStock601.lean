import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_24 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-4,s+1) (s-4,s-2) (s-7,s-1) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_211.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_25 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-4,s+1) (s-4,s-2) (s-7,s) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-7) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-7):P45).2+lane96_115.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_26 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-5) (s-6,s-4) := by
  have id : lane96_587∈topBook96.toList := by decide
  have room : room96 n (s-4,s-6) lane96_587 := by simp [room96,lane96_587];omega
  have pay : 2*((s-4,s-6):P45).2+lane96_587.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_587];omega
  have got := topWin96 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_587,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_27 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-5) (s-6,s-3) := by
  have id : lane96_557∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_557 := by simp [room96,lane96_557];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_557.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_557];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_557,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_28 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-5) (s-5,s-4) := by
  have id : lane96_131∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_131 := by simp [room96,lane96_131];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_131.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_131];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_131,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_29 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-5) (s-5,s-2) := by
  have id : lane96_125∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_125 := by simp [room96,lane96_125];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_125.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_125];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_125,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_30 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-5) (s-4,s-3) := by
  have id : lane96_559∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_559 := by simp [room96,lane96_559];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_559.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_559];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_559,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_31 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-2) (s-5,s-5) := by
  have id : lane96_609∈topBook96.toList := by decide
  have room : room96 n (s-5,s-5) lane96_609 := by simp [room96,lane96_609];omega
  have pay : 2*((s-5,s-5):P45).2+lane96_609.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_609];omega
  have got := topWin96 (z:=(s-5,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_609,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_32 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-2) (s-5,s-3) := by
  have id : lane96_255∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_255 := by simp [room96,lane96_255];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_255.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_255];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_255,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_33 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-3,s-2) (s-4,s-5) := by
  have id : lane96_611∈topBook96.toList := by decide
  have room : room96 n (s-5,s-4) lane96_611 := by simp [room96,lane96_611];omega
  have pay : 2*((s-5,s-4):P45).2+lane96_611.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_611];omega
  have got := topWin96 (z:=(s-5,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_611,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_34 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-6,s-5) := by
  have id : lane96_599∈topBook96.toList := by decide
  have room : room96 n (s-5,s-6) lane96_599 := by simp [room96,lane96_599];omega
  have pay : 2*((s-5,s-6):P45).2+lane96_599.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_599];omega
  have got := topWin96 (z:=(s-5,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_599,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_35 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-6,s-4) := by
  have id : lane96_591∈topBook96.toList := by decide
  have room : room96 n (s-4,s-6) lane96_591 := by simp [room96,lane96_591];omega
  have pay : 2*((s-4,s-6):P45).2+lane96_591.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_591];omega
  have got := topWin96 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_591,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_36 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-6,s-3) := by
  have id : lane96_577∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_577 := by simp [room96,lane96_577];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_577.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_577];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_577,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_37 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-5,s-5) := by
  have id : lane96_565∈topBook96.toList := by decide
  have room : room96 n (s-5,s-5) lane96_565 := by simp [room96,lane96_565];omega
  have pay : 2*((s-5,s-5):P45).2+lane96_565.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_565];omega
  have got := topWin96 (z:=(s-5,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_565,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_38 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-5,s-4) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_561.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_39 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-4,s-5) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-5,s-4) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-5,s-4):P45).2+lane96_547.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-5,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_40 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-4,s-3) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_537.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_41 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-3,s-4) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-4,s-3) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-4,s-3):P45).2+lane96_539.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-4,s-3)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_42 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-1) (s-2,s-6) (s-3,s-3) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_543.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_43 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s) (s-3,s-5) (s-5,s-2) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_239.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_44 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s) (s-3,s-5) (s-5,s-1) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_205.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_45 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s) (s-3,s-5) (s-4,s-3) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_241.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_46 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-3,s-5) (s-5,s-4) := by
  have id : lane96_563∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_563 := by simp [room96,lane96_563];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_563.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_563];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_563,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_47 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-3,s-5) (s-5,s-2) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_529.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_47

end OMA.S_oeis_a225551.NearWestRecovery
