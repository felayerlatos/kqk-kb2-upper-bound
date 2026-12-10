import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_0 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-2) (s-4,s-7) (s-3,s-5) := by
  have id : lane96_445∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_445 := by simp [room96,lane96_445];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_445.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_445];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_445,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_1 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-2) (s-4,s-7) (s-3,s-4) := by
  have id : lane96_299∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_299 := by simp [room96,lane96_299];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_299.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_299];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_299,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_2 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-2) (s-4,s-7) (s-2,s-6) := by
  have id : lane96_351∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_351 := by simp [room96,lane96_351];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_351.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_351];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_351,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_3 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-2) (s-4,s-7) (s-2,s-4) := by
  have id : lane96_73∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_73 := by simp [room96,lane96_73];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_73.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_73];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_73,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_4 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-2) (s-3,s-6) (s-1,s-5) := by
  have id : lane96_198∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_198 := by simp [room96,lane96_198];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_198.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_198];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_198,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_5 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-1) (s-5,s-5) (s-4,s-3) := by
  have id : lane96_761∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_761 := by simp [room96,lane96_761];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_761.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_761];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_761,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_6 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-1) (s-5,s-5) (s-4,s-1) := by
  have id : lane96_53∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_53 := by simp [room96,lane96_53];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_53.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_53];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_53,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_7 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s-1) (s,s-4) (s-3,s-3) := by
  have id : lane104_529∈topBook104.toList := by decide
  have room : room96 n (s-3,s-3) lane104_529 := by simp [room96,lane104_529];omega
  have pay : 2*((s-3,s-3):P45).2+lane104_529.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_529];omega
  have got := topWin104 (z:=(s-3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_8 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-3) (s+3,s) (s-2,s-6) := by
  have id : lane104_429∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_429 := by simp [room96,lane104_429];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_429.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_429];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_9 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-3) (s+3,s) (s-1,s-6) := by
  have id : lane104_426∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_426 := by simp [room96,lane104_426];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_426.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_426];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_426,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_10 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-3) (s+3,s) (s,s-6) := by
  have id : lane104_422∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_422 := by simp [room96,lane104_422];omega
  have pay : 2*((s,s-6):P45).2+lane104_422.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_422];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_422,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_11 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-3) (s+3,s) (s,s-5) := by
  have id : lane104_424∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_424 := by simp [room96,lane104_424];omega
  have pay : 2*((s,s-5):P45).2+lane104_424.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_424];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_424,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_12 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-2) (s+1,s) (s-1,s-5) := by
  have id : lane104_234∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_234 := by simp [room96,lane104_234];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_234.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_234];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_234,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_13 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-2) (s+1,s) (s-1,s-4) := by
  have id : lane104_834∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_834 := by simp [room96,lane104_834];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_834.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_834];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_834,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_14 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-2) (s+1,s) (s,s-5) := by
  have id : lane104_836∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_836 := by simp [room96,lane104_836];omega
  have pay : 2*((s,s-5):P45).2+lane104_836.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_836];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_836,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_15 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-7,s) (s-5,s-1) := by
  have id : lane96_624∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_624 := by simp [room96,lane96_624];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_624.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_624];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_624,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_16 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-7,s) (s-4,s-2) := by
  have id : lane96_633∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_633 := by simp [room96,lane96_633];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_633.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_633];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_633,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_17 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-7,s) (s-3,s-2) := by
  have id : lane96_635∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_635 := by simp [room96,lane96_635];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_635.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_635];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_635,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_18 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-7,s) (s-3,s-1) := by
  have id : lane96_630∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_630 := by simp [room96,lane96_630];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_630.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_630];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_630,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_19 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-6,s-5) (s-5,s-3) := by
  have id : lane104_691∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_691 := by simp [room96,lane104_691];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_691.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_691];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_691,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_20 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-6,s-5) (s-5,s-2) := by
  have id : lane96_165∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_165 := by simp [room96,lane96_165];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_165.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_165];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_21 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-6,s-5) (s-5,s-1) := by
  have id : lane104_673∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_673 := by simp [room96,lane104_673];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_673.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_673];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_673,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_22 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-6,s-5) (s-4,s-1) := by
  have id : lane104_547∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_547 := by simp [room96,lane104_547];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_547.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_547];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_23 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-6,s-5) (s-3,s-3) := by
  have id : lane104_701∈topBook104.toList := by decide
  have room : room96 n (s-3,s-3) lane104_701 := by simp [room96,lane104_701];omega
  have pay : 2*((s-3,s-3):P45).2+lane104_701.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_701];omega
  have got := topWin104 (z:=(s-3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_701,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_23

end OMA.S_oeis_a225551.SolUpper105
