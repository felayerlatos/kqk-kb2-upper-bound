import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_120 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+3,s-5) (s+1,s-6) := by
  have id : lane96_704∈topBook96.toList := by decide
  have room : room96 n (s+1,s-6) lane96_704 := by simp [room96,lane96_704];omega
  have pay : 2*((s+1,s-6):P45).2+lane96_704.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_704];omega
  have got := topWin96 (z:=(s+1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_704,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_121 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-5,s-4) (s-4,s-6) := by
  have id : lane104_697∈topBook104.toList := by decide
  have room : room96 n (s-4,s-6) lane104_697 := by simp [room96,lane104_697];omega
  have pay : 2*((s-4,s-6):P45).2+lane104_697.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_697];omega
  have got := topWin104 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_697,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_122 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-5,s-4) (s-2,s-6) := by
  have id : lane104_475∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_475 := by simp [room96,lane104_475];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_475.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_475];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_475,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_123 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-5,s-4) (s-2,s-5) := by
  have id : lane104_695∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_695 := by simp [room96,lane104_695];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_695.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_695];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_695,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_124 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-4) (s-3,s-7) := by
  have id : lane104_443∈topBook104.toList := by decide
  have room : room96 n (s-3,s-7) lane104_443 := by simp [room96,lane104_443];omega
  have pay : 2*((s-3,s-7):P45).2+lane104_443.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_443];omega
  have got := topWin104 (z:=(s-3,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_443,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_125 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-4) (s-3,s-6) := by
  have id : lane104_659∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_659 := by simp [room96,lane104_659];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_659.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_659];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_659,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_126 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-4) (s-2,s-7) := by
  have id : lane104_185∈topBook104.toList := by decide
  have room : room96 n (s-2,s-7) lane104_185 := by simp [room96,lane104_185];omega
  have pay : 2*((s-2,s-7):P45).2+lane104_185.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_185];omega
  have got := topWin104 (z:=(s-2,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_185,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_127 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-4) (s-2,s-5) := by
  have id : lane104_347∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_347 := by simp [room96,lane104_347];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_347.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_347];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_347,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_128 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-4) (s-1,s-6) := by
  have id : lane104_351∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_351 := by simp [room96,lane104_351];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_351.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_351];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_351,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_129 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-4) (s-1,s-5) := by
  have id : lane104_331∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_331 := by simp [room96,lane104_331];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_331.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_331];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_331,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_130 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-3,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_367.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_131 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_365.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_132 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_79.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_133 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-3,s-4) (s-2,s-7) := by
  have id : lane104_923∈topBook104.toList := by decide
  have room : room96 n (s-2,s-7) lane104_923 := by simp [room96,lane104_923];omega
  have pay : 2*((s-2,s-7):P45).2+lane104_923.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_923];omega
  have got := topWin104 (z:=(s-2,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_923,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_134 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-3,s-4) (s-2,s-6) := by
  have id : lane104_303∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_303 := by simp [room96,lane104_303];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_303.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_303];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_303,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_135 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-3,s-4) (s-1,s-7) := by
  have id : lane104_19∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_19 := by simp [room96,lane104_19];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_19.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_19];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_19,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_136 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-3,s-4) (s-1,s-5) := by
  have id : lane104_921∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_921 := by simp [room96,lane104_921];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_921.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_921];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_921,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_137 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-3,s-4) (s,s-6) := by
  have id : lane104_64∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_64 := by simp [room96,lane104_64];omega
  have pay : 2*((s,s-6):P45).2+lane104_64.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_64];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_64,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_138 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-3,s-4) (s,s-5) := by
  have id : lane104_196∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_196 := by simp [room96,lane104_196];omega
  have pay : 2*((s,s-5):P45).2+lane104_196.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_196];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_196,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_139 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-2,s-4) (s-1,s-7) := by
  have id : lane104_39∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_39 := by simp [room96,lane104_39];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_39.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_39];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_39,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_140 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-2,s-4) (s,s-7) := by
  have id : lane104_1058∈topBook104.toList := by decide
  have room : room96 n (s,s-7) lane104_1058 := by simp [room96,lane104_1058];omega
  have pay : 2*((s,s-7):P45).2+lane104_1058.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1058];omega
  have got := topWin104 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1058,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_141 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-2,s-4) (s,s-5) := by
  have id : lane104_30∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_30 := by simp [room96,lane104_30];omega
  have pay : 2*((s,s-5):P45).2+lane104_30.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_30];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_30,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_142 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-1,s-4) (s,s-6) := by
  have id : lane104_96∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_96 := by simp [room96,lane104_96];omega
  have pay : 2*((s,s-6):P45).2+lane104_96.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_96];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_96,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_143 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-1,s-4) (s+2,s-6) := by
  have id : lane104_98∈topBook104.toList := by decide
  have room : room96 n (s+2,s-6) lane104_98 := by simp [room96,lane104_98];omega
  have pay : 2*((s+2,s-6):P45).2+lane104_98.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_98];omega
  have got := topWin104 (z:=(s+2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_98,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_143

end OMA.S_oeis_a225551.NearWestRecovery
