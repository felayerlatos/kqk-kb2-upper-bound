import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_144 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-1,s-4) (s+2,s-5) := by
  have id : lane104_310∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_310 := by simp [room96,lane104_310];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_310.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_310];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_310,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_145 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-6) := by
  have id : lane104_85∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_85 := by simp [room96,lane104_85];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_85.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_85];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_146 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-5) := by
  have id : lane104_797∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_797 := by simp [room96,lane104_797];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_797.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_797];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_797,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_147 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-1,s-6) := by
  have id : lane104_48∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_48 := by simp [room96,lane104_48];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_48.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_48];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_48,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_148 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-5) := by
  have id : lane104_1027∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_1027 := by simp [room96,lane104_1027];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_1027.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1027];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1027,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_149 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-4) := by
  have id : lane104_1029∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_1029 := by simp [room96,lane104_1029];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_1029.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1029];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1029,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_150 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s,s-5) := by
  have id : lane104_52∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_52 := by simp [room96,lane104_52];omega
  have pay : 2*((s,s-5):P45).2+lane104_52.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_52];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_52,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_151 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-5,s-3) (s-4,s-5) := by
  have id : lane96_271∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_271 := by simp [room96,lane96_271];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_271.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_271];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_271,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_152 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-5,s-3) (s-2,s-5) := by
  have id : lane104_161∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_161 := by simp [room96,lane104_161];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_161.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_161];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_161,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_153 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-5,s-3) (s-2,s-4) := by
  have id : lane104_327∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_327 := by simp [room96,lane104_327];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_327.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_327];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_327,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_154 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-4,s-3) (s-3,s-6) := by
  have id : lane104_167∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_167 := by simp [room96,lane104_167];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_167.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_167];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_167,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_155 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-4,s-3) (s-2,s-6) := by
  have id : lane104_3∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_3 := by simp [room96,lane104_3];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_3.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_3];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_3,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_156 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-4,s-3) (s-2,s-4) := by
  have id : lane104_103∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_103 := by simp [room96,lane104_103];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_103.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_103];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_103,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_157 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-3,s-4) (s-2,s-6) := by
  have id : lane104_659∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_659 := by simp [room96,lane104_659];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_659.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_659];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_659,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_158 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-3,s-4) (s,s-6) := by
  have id : lane104_351∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_351 := by simp [room96,lane104_351];omega
  have pay : 2*((s,s-6):P45).2+lane104_351.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_351];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_351,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_159 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-3,s-4) (s,s-5) := by
  have id : lane104_331∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_331 := by simp [room96,lane104_331];omega
  have pay : 2*((s,s-5):P45).2+lane104_331.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_331];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_331,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_160 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-2,s-4) (s-1,s-7) := by
  have id : lane104_923∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_923 := by simp [room96,lane104_923];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_923.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_923];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_923,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_161 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-2,s-4) (s,s-7) := by
  have id : lane104_19∈topBook104.toList := by decide
  have room : room96 n (s,s-7) lane104_19 := by simp [room96,lane104_19];omega
  have pay : 2*((s,s-7):P45).2+lane104_19.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_19];omega
  have got := topWin104 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_19,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_162 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s-2,s-4) (s,s-5) := by
  have id : lane104_921∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_921 := by simp [room96,lane104_921];omega
  have pay : 2*((s,s-5):P45).2+lane104_921.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_921];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_921,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_163 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s,s-4) (s-1,s-7) := by
  have id : lane104_9∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_9 := by simp [room96,lane104_9];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_9.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_9];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_9,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_164 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s,s-4) (s-1,s-6) := by
  have id : lane104_97∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_97 := by simp [room96,lane104_97];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_97.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_97];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_97,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_165 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s,s-4) (s+1,s-7) := by
  have id : lane104_8∈topBook104.toList := by decide
  have room : room96 n (s+1,s-7) lane104_8 := by simp [room96,lane104_8];omega
  have pay : 2*((s+1,s-7):P45).2+lane104_8.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_8];omega
  have got := topWin104 (z:=(s+1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_8,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_166 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-1) (s,s-4) (s+1,s-6) := by
  have id : lane104_96∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_96 := by simp [room96,lane104_96];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_96.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_96];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_96,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_166

end OMA.S_oeis_a225551.NearWestRecovery
