import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_48 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-3,s-5) (s-5,s-1) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_571.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_49 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-3,s-5) (s-5,s) := by
  have id : lane96_523∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_523 := by simp [room96,lane96_523];omega
  have pay : 2*((s,s-5):P45).2+lane96_523.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_523];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_50 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-3,s-5) (s-4,s-2) := by
  have id : lane96_535∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_535 := by simp [room96,lane96_535];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_535.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_535];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_535,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_51 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-2,s-4) (s-6,s-3) := by
  have id : lane96_599∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_599 := by simp [room96,lane96_599];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_599.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_599];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_599,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_52 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-2,s-4) (s-6,s-2) := by
  have id : lane96_591∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_591 := by simp [room96,lane96_591];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_591.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_591];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_591,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_53 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-2,s-4) (s-5,s-3) := by
  have id : lane96_565∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_565 := by simp [room96,lane96_565];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_565.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_565];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_565,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_54 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-2,s-4) (s-5,s-2) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_561.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_55 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-2,s-4) (s-4,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_547.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_56 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+1) (s-2,s-4) (s-3,s-2) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_539.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_57 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-4,s-4) (s-6,s-3) := by
  have id : lane96_277∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_277 := by simp [room96,lane96_277];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_277.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_277];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_277,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_58 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-4,s-4) (s-6,s-1) := by
  have id : lane96_265∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_265 := by simp [room96,lane96_265];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_265.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_265];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_265,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_59 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-4,s-4) (s-6,s) := by
  have id : lane96_781∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_781 := by simp [room96,lane96_781];omega
  have pay : 2*((s,s-6):P45).2+lane96_781.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_781];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_781,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_60 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-4,s-4) (s-5,s-2) := by
  have id : lane96_787∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_787 := by simp [room96,lane96_787];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_787.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_787];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_787,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_61 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-4,s-4) (s-5,s-1) := by
  have id : lane96_275∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_275 := by simp [room96,lane96_275];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_275.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_275];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_275,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_62 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-4,s-4) (s-5,s) := by
  have id : lane96_783∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_783 := by simp [room96,lane96_783];omega
  have pay : 2*((s,s-5):P45).2+lane96_783.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_783];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_783,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_63 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-4) (s-5,s-3) := by
  have id : lane96_563∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_563 := by simp [room96,lane96_563];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_563.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_563];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_563,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_64 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-4) (s-5,s-1) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_529.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_65 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-4) (s-4,s-1) := by
  have id : lane96_535∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_535 := by simp [room96,lane96_535];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_535.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_535];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_535,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_66 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-3) (s-6,s-2) := by
  have id : lane96_281∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_281 := by simp [room96,lane96_281];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_281.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_281];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_281,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_67 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-3) (s-6,s-1) := by
  have id : lane96_279∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_279 := by simp [room96,lane96_279];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_279.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_279];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_279,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_68 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-3) (s-4,s-1) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_241.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_69 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-2) (s-6,s-1) := by
  have id : lane96_587∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_587 := by simp [room96,lane96_587];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_587.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_587];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_587,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_70 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-2) (s-6,s) := by
  have id : lane96_557∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_557 := by simp [room96,lane96_557];omega
  have pay : 2*((s,s-6):P45).2+lane96_557.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_557];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_557,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_71 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-2) (s-5,s-1) := by
  have id : lane96_131∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_131 := by simp [room96,lane96_131];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_131.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_131];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_131,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_71

end OMA.S_oeis_a225551.NearWestRecovery
