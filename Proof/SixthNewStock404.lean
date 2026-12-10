import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_140 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-2,s-3) (s-3,s) := by
  have id : lane96_109∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_109 := by simp [room96,lane96_109];omega
  have pay : 2*((s,s-3):P45).2+lane96_109.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_109];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_109,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_141 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-2,s-2) (s-5,s-1) := by
  have id : lane96_451∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_451 := by simp [room96,lane96_451];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_451.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_451];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_451,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_142 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-2,s-2) (s-5,s) := by
  have id : lane96_45∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_45 := by simp [room96,lane96_45];omega
  have pay : 2*((s,s-5):P45).2+lane96_45.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_45];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_45,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_143 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-2,s-2) (s-3,s) := by
  have id : lane96_77∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_77 := by simp [room96,lane96_77];omega
  have pay : 2*((s,s-3):P45).2+lane96_77.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_77];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_77,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_144 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-3,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_239.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_145 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-3,s) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s,s-3):P45).2+lane96_205.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_146 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-2,s-2) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-2,s-2) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-2,s-2):P45).2+lane96_241.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-2,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_147 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s-1,s-4) := by
  have id : lane104_57∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_57 := by simp [room96,lane104_57];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_57.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_57];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_57,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_148 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s,s-4) := by
  have id : lane104_542∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_542 := by simp [room96,lane104_542];omega
  have pay : 2*((s,s-4):P45).2+lane104_542.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_542];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_542,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_149 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s,s-3) := by
  have id : lane104_544∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_544 := by simp [room96,lane104_544];omega
  have pay : 2*((s,s-3):P45).2+lane104_544.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_544];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_544,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_150 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s+1,s-4) := by
  have id : lane104_232∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_232 := by simp [room96,lane104_232];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_232.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_232];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_232,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_151 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s) (s+1,s-3) := by
  have id : lane104_596∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_596 := by simp [room96,lane104_596];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_596.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_596];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_596,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_152 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s) (s+1,s-3) := by
  have id : lane96_226∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_226 := by simp [room96,lane96_226];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_226.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_226];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_226,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_153 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s) (s+2,s-3) := by
  have id : lane96_228∈topBook96.toList := by decide
  have room : room96 n (s+2,s-3) lane96_228 := by simp [room96,lane96_228];omega
  have pay : 2*((s+2,s-3):P45).2+lane96_228.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_228];omega
  have got := topWin96 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_228,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_154 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-2) (s-2,s-4) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_367.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_155 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-2) (s,s-4) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s,s-4):P45).2+lane96_365.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_156 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-2) (s,s-3) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s,s-3):P45).2+lane96_79.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_157 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-2,s-2) (s-1,s-5) := by
  have id : lane104_913∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_913 := by simp [room96,lane104_913];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_913.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_913];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_913,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_158 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-2,s-2) (s,s-5) := by
  have id : lane104_445∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_445 := by simp [room96,lane104_445];omega
  have pay : 2*((s,s-5):P45).2+lane104_445.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_445];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_445,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_159 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-2,s-2) (s,s-3) := by
  have id : lane104_343∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_343 := by simp [room96,lane104_343];omega
  have pay : 2*((s,s-3):P45).2+lane104_343.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_343];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_343,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_160 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+4,s-3) (s,s-5) := by
  have id : lane104_468∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_468 := by simp [room96,lane104_468];omega
  have pay : 2*((s,s-5):P45).2+lane104_468.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_468];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_468,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_161 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+4,s-3) (s,s-4) := by
  have id : lane104_472∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_472 := by simp [room96,lane104_472];omega
  have pay : 2*((s,s-4):P45).2+lane104_472.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_472];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_472,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_162 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+4,s-3) (s+1,s-5) := by
  have id : lane104_474∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_474 := by simp [room96,lane104_474];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_474.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_474];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_474,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_163 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+4,s-3) (s+2,s-4) := by
  have id : lane104_476∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_476 := by simp [room96,lane104_476];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_476.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_476];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_476,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_163

end OMA.S_oeis_a225551.NearWestRecovery
