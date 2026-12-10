import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_267 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-2) (s+2,s) (s,s-5) := by
  have id : lane96_40∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_40 := by simp [room96,lane96_40];omega
  have pay : 2*((s,s-5):P45).2+lane96_40.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_40];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_40,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_268 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-2) (s+2,s) (s,s-4) := by
  have id : lane96_762∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_762 := by simp [room96,lane96_762];omega
  have pay : 2*((s,s-4):P45).2+lane96_762.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_762];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_762,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_269 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-2) (s+2,s) (s+1,s-5) := by
  have id : lane96_220∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_220 := by simp [room96,lane96_220];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_220.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_220];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_220,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_270 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-3,s-4) := by
  have id : lane96_113∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_113 := by simp [room96,lane96_113];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_113.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_113];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_113,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_271 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-1,s-4) := by
  have id : lane96_85∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_85 := by simp [room96,lane96_85];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_85.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_85];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_272 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-1,s-3) := by
  have id : lane96_109∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_109 := by simp [room96,lane96_109];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_109.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_109];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_109,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_273 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-6) := by
  have id : lane104_455∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_455 := by simp [room96,lane104_455];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_455.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_455];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_455,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_274 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-5) := by
  have id : lane104_459∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_459 := by simp [room96,lane104_459];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_459.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_459];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_459,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_275 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-4) := by
  have id : lane104_345∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_345 := by simp [room96,lane104_345];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_345.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_345];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_345,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_276 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-1,s-6) := by
  have id : lane104_447∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_447 := by simp [room96,lane104_447];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_447.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_447];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_277 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-6) := by
  have id : lane104_355∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_355 := by simp [room96,lane104_355];omega
  have pay : 2*((s,s-6):P45).2+lane104_355.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_355];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_355,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_278 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-4) := by
  have id : lane104_227∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_227 := by simp [room96,lane104_227];omega
  have pay : 2*((s,s-4):P45).2+lane104_227.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_227];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_279 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-3) := by
  have id : lane104_335∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_335 := by simp [room96,lane104_335];omega
  have pay : 2*((s,s-3):P45).2+lane104_335.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_335];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_335,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_280 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-3,s-6) := by
  have id : lane104_87∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_87 := by simp [room96,lane104_87];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_87.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_87];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_87,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_281 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-3,s-5) := by
  have id : lane104_101∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_101 := by simp [room96,lane104_101];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_101.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_101];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_101,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_282 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-3,s-4) := by
  have id : lane104_159∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_159 := by simp [room96,lane104_159];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_159.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_159];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_159,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_283 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-2,s-5) := by
  have id : lane104_113∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_113 := by simp [room96,lane104_113];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_113.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_113];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_113,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_284 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-2,s-4) := by
  have id : lane104_67∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_67 := by simp [room96,lane104_67];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_67.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_67];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_67,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_285 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-1,s-6) := by
  have id : lane104_37∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_37 := by simp [room96,lane104_37];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_37.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_37];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_37,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_286 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s-1,s-4) := by
  have id : lane104_51∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_51 := by simp [room96,lane104_51];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_51.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_51];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_51,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_287 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+1,s-3) (s,s-6) := by
  have id : lane104_28∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_28 := by simp [room96,lane104_28];omega
  have pay : 2*((s,s-6):P45).2+lane104_28.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_28];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_28,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_288 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s+1,s-2) (s+4,s) (s+3,s-3) := by
  have id : lane96_236∈topBook96.toList := by decide
  have room : room96 n (s+3,s-3) lane96_236 := by simp [room96,lane96_236];omega
  have pay : 2*((s+3,s-3):P45).2+lane96_236.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_236];omega
  have got := topWin96 (z:=(s+3,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_236,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_288

end OMA.S_oeis_a225551.NearWestRecovery
