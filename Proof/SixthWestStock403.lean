import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_361 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+5,s-7) (s+3,s-6) := by
  have id : lane104_686∈topBook104.toList := by decide
  have room : room96 n (s+3,s-6) lane104_686 := by simp [room96,lane104_686];omega
  have pay : 2*((s+3,s-6):P45).2+lane104_686.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_686];omega
  have got := topWin104 (z:=(s+3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_686,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_362 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+1,s-4) (s+2,s-7) := by
  have id : lane104_8∈topBook104.toList := by decide
  have room : room96 n (s+2,s-7) lane104_8 := by simp [room96,lane104_8];omega
  have pay : 2*((s+2,s-7):P45).2+lane104_8.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_8];omega
  have got := topWin104 (z:=(s+2,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_8,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_363 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+1,s-4) (s+3,s-7) := by
  have id : lane104_90∈topBook104.toList := by decide
  have room : room96 n (s+3,s-7) lane104_90 := by simp [room96,lane104_90];omega
  have pay : 2*((s+3,s-7):P45).2+lane104_90.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_90];omega
  have got := topWin104 (z:=(s+3,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_90,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_364 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+1,s-4) (s+3,s-5) := by
  have id : lane104_308∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_308 := by simp [room96,lane104_308];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_308.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_308];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_308,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_365 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-8) (s+2,s-7) := by
  have id : lane104_464∈topBook104.toList := by decide
  have room : room96 n (s+2,s-7) lane104_464 := by simp [room96,lane104_464];omega
  have pay : 2*((s+2,s-7):P45).2+lane104_464.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_464];omega
  have got := topWin104 (z:=(s+2,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_464,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_366 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-8) (s+2,s-6) := by
  have id : lane104_532∈topBook104.toList := by decide
  have room : room96 n (s+2,s-6) lane104_532 := by simp [room96,lane104_532];omega
  have pay : 2*((s+2,s-6):P45).2+lane104_532.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_532];omega
  have got := topWin104 (z:=(s+2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_532,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_367 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-8) (s+3,s-7) := by
  have id : lane104_646∈topBook104.toList := by decide
  have room : room96 n (s+3,s-7) lane104_646 := by simp [room96,lane104_646];omega
  have pay : 2*((s+3,s-7):P45).2+lane104_646.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_646];omega
  have got := topWin104 (z:=(s+3,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_646,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_368 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-8) (s+3,s-5) := by
  have id : lane104_988∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_988 := by simp [room96,lane104_988];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_988.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_988];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_988,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_369 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-8) (s+4,s-6) := by
  have id : lane104_708∈topBook104.toList := by decide
  have room : room96 n (s+4,s-6) lane104_708 := by simp [room96,lane104_708];omega
  have pay : 2*((s+4,s-6):P45).2+lane104_708.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_708];omega
  have got := topWin104 (z:=(s+4,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_708,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_370 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-8) (s+4,s-5) := by
  have id : lane104_990∈topBook104.toList := by decide
  have room : room96 n (s+4,s-5) lane104_990 := by simp [room96,lane104_990];omega
  have pay : 2*((s+4,s-5):P45).2+lane104_990.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_990];omega
  have got := topWin104 (z:=(s+4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_990,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_371 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-5) (s+2,s-7) := by
  have id : lane104_146∈topBook104.toList := by decide
  have room : room96 n (s+2,s-7) lane104_146 := by simp [room96,lane104_146];omega
  have pay : 2*((s+2,s-7):P45).2+lane104_146.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_146];omega
  have got := topWin104 (z:=(s+2,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_146,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_372 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-5) (s+2,s-6) := by
  have id : lane104_170∈topBook104.toList := by decide
  have room : room96 n (s+2,s-6) lane104_170 := by simp [room96,lane104_170];omega
  have pay : 2*((s+2,s-6):P45).2+lane104_170.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_170];omega
  have got := topWin104 (z:=(s+2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_170,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_373 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-5) (s+4,s-7) := by
  have id : lane104_722∈topBook104.toList := by decide
  have room : room96 n (s+4,s-7) lane104_722 := by simp [room96,lane104_722];omega
  have pay : 2*((s+4,s-7):P45).2+lane104_722.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_722];omega
  have got := topWin104 (z:=(s+4,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_722,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_374 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-3) (s+3,s-6) := by
  have id : lane104_2∈topBook104.toList := by decide
  have room : room96 n (s+3,s-6) lane104_2 := by simp [room96,lane104_2];omega
  have pay : 2*((s+3,s-6):P45).2+lane104_2.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_2];omega
  have got := topWin104 (z:=(s+3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_2,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_375 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-3) (s+3,s-4) := by
  have id : lane104_102∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_102 := by simp [room96,lane104_102];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_102.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_102];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_102,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_376 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-3) (s+4,s-6) := by
  have id : lane104_166∈topBook104.toList := by decide
  have room : room96 n (s+4,s-6) lane104_166 := by simp [room96,lane104_166];omega
  have pay : 2*((s+4,s-6):P45).2+lane104_166.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_166];omega
  have got := topWin104 (z:=(s+4,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_166,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_377 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s,s-3) (s+1,s-5) := by
  have id : lane104_35∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_35 := by simp [room96,lane104_35];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_35.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_35];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_35,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_378 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s,s-3) (s+3,s-5) := by
  have id : lane104_84∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_84 := by simp [room96,lane104_84];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_84.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_84];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_84,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_379 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s,s-3) (s+3,s-4) := by
  have id : lane104_156∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_156 := by simp [room96,lane104_156];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_156.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_156];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_156,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_380 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-7) (s+1,s-6) := by
  have id : lane104_152∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_152 := by simp [room96,lane104_152];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_152.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_152];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_152,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_381 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-7) (s+1,s-5) := by
  have id : lane104_192∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_192 := by simp [room96,lane104_192];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_192.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_192];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_192,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_382 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-7) (s+2,s-5) := by
  have id : lane104_532∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_532 := by simp [room96,lane104_532];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_532.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_532];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_532,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_383 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-7) (s+3,s-6) := by
  have id : lane104_646∈topBook104.toList := by decide
  have room : room96 n (s+3,s-6) lane104_646 := by simp [room96,lane104_646];omega
  have pay : 2*((s+3,s-6):P45).2+lane104_646.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_646];omega
  have got := topWin104 (z:=(s+3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_646,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_384 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-4) (s+2,s-6) := by
  have id : lane104_146∈topBook104.toList := by decide
  have room : room96 n (s+2,s-6) lane104_146 := by simp [room96,lane104_146];omega
  have pay : 2*((s+2,s-6):P45).2+lane104_146.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_146];omega
  have got := topWin104 (z:=(s+2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_146,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_384

end OMA.S_oeis_a225551.NearWestRecovery
