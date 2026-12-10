import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_72 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s,s-5) (s-3,s-7) := by
  have id : lane96_155∈topBook96.toList := by decide
  have room : room96 n (s-3,s-7) lane96_155 := by simp [room96,lane96_155];omega
  have pay : 2*((s-3,s-7):P45).2+lane96_155.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_155];omega
  have got := topWin96 (z:=(s-3,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_155,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_73 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s,s-5) (s-3,s-6) := by
  have id : lane96_381∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_381 := by simp [room96,lane96_381];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_381.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_381];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_381,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_74 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s,s-5) (s-1,s-7) := by
  have id : lane96_90∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_90 := by simp [room96,lane96_90];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_90.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_90];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_90,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_75 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s+1,s-4) (s-1,s-7) := by
  have id : lane96_92∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_92 := by simp [room96,lane96_92];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_92.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_92];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_92,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_76 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s+1,s-4) (s-1,s-5) := by
  have id : lane96_156∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_156 := by simp [room96,lane96_156];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_156.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_156];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_156,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_77 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s+1,s-4) (s,s-7) := by
  have id : lane96_222∈topBook96.toList := by decide
  have room : room96 n (s,s-7) lane96_222 := by simp [room96,lane96_222];omega
  have pay : 2*((s,s-7):P45).2+lane96_222.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_222];omega
  have got := topWin96 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_222,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_78 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-5,s-3) (s-4,s-5) := by
  have id : lane96_113∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_113 := by simp [room96,lane96_113];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_113.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_113];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_113,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_79 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-5,s-3) (s-2,s-5) := by
  have id : lane96_85∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_85 := by simp [room96,lane96_85];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_85.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_85];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_80 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-5,s-3) (s-2,s-4) := by
  have id : lane96_109∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_109 := by simp [room96,lane96_109];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_109.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_109];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_109,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_81 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-3,s-7) := by
  have id : lane104_455∈topBook104.toList := by decide
  have room : room96 n (s-3,s-7) lane104_455 := by simp [room96,lane104_455];omega
  have pay : 2*((s-3,s-7):P45).2+lane104_455.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_455];omega
  have got := topWin104 (z:=(s-3,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_455,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_82 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-3,s-6) := by
  have id : lane104_459∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_459 := by simp [room96,lane104_459];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_459.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_459];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_459,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_83 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-3,s-5) := by
  have id : lane104_345∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_345 := by simp [room96,lane104_345];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_345.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_345];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_345,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_84 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-2,s-7) := by
  have id : lane104_447∈topBook104.toList := by decide
  have room : room96 n (s-2,s-7) lane104_447 := by simp [room96,lane104_447];omega
  have pay : 2*((s-2,s-7):P45).2+lane104_447.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_447];omega
  have got := topWin104 (z:=(s-2,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_85 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-2,s-6) := by
  have id : lane104_917∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_917 := by simp [room96,lane104_917];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_917.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_917];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_917,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_86 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-2,s-4) := by
  have id : lane104_251∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_251 := by simp [room96,lane104_251];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_251.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_251];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_251,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_87 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-1,s-5) := by
  have id : lane104_227∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_227 := by simp [room96,lane104_227];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_227.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_227];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_88 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-4,s-3) (s-1,s-4) := by
  have id : lane104_335∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_335 := by simp [room96,lane104_335];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_335.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_335];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_335,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_89 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-3,s-3) (s-2,s-7) := by
  have id : lane104_925∈topBook104.toList := by decide
  have room : room96 n (s-2,s-7) lane104_925 := by simp [room96,lane104_925];omega
  have pay : 2*((s-2,s-7):P45).2+lane104_925.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_925];omega
  have got := topWin104 (z:=(s-2,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_925,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_90 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-3,s-3) (s-2,s-6) := by
  have id : lane96_223∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_223 := by simp [room96,lane96_223];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_223.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_223];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_223,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_91 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-3,s-3) (s-2,s-5) := by
  have id : lane96_453∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_453 := by simp [room96,lane96_453];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_453.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_453];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_453,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_92 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-3,s-3) (s-1,s-7) := by
  have id : lane96_391∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_391 := by simp [room96,lane96_391];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_391.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_391];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_391,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_93 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-3,s-3) (s-1,s-6) := by
  have id : lane96_93∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_93 := by simp [room96,lane96_93];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_93.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_93];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_93,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_94 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-3,s-3) (s-1,s-4) := by
  have id : lane104_69∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_69 := by simp [room96,lane104_69];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_69.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_69];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_69,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_95 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-2,s-3) (s-1,s-7) := by
  have id : lane104_1045∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_1045 := by simp [room96,lane104_1045];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_1045.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1045];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1045,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_95

end OMA.S_oeis_a225551.NearWestRecovery
