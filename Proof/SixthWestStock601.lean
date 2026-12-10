import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_24 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-4) (s-4,s-7) := by
  have id : lane104_437∈topBook104.toList := by decide
  have room : room96 n (s-4,s-7) lane104_437 := by simp [room96,lane104_437];omega
  have pay : 2*((s-4,s-7):P45).2+lane104_437.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_437];omega
  have got := topWin104 (z:=(s-4,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_437,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_25 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-4) (s-4,s-6) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-4,s-6) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-4,s-6):P45).2+lane96_367.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_26 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-4) (s-3,s-7) := by
  have id : lane104_143∈topBook104.toList := by decide
  have room : room96 n (s-3,s-7) lane104_143 := by simp [room96,lane104_143];omega
  have pay : 2*((s-3,s-7):P45).2+lane104_143.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_143];omega
  have got := topWin104 (z:=(s-3,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_143,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_27 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-4) (s-3,s-5) := by
  have id : lane96_111∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_111 := by simp [room96,lane96_111];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_111.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_111];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_111,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_28 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-4) (s-2,s-6) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_365.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_29 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-4) (s-2,s-5) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_79.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_30 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-2) (s-4,s-5) := by
  have id : lane104_523∈topBook104.toList := by decide
  have room : room96 n (s-4,s-5) lane104_523 := by simp [room96,lane104_523];omega
  have pay : 2*((s-4,s-5):P45).2+lane104_523.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_523];omega
  have got := topWin104 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_31 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-2) (s-3,s-5) := by
  have id : lane104_521∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_521 := by simp [room96,lane104_521];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_521.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_521];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_521,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_32 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-6,s-5) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-5,s-6) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-5,s-6):P45).2+lane96_429.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-5,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_33 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-6,s-3) := by
  have id : lane96_285∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_285 := by simp [room96,lane96_285];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_285.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_285];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_285,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_34 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-6,s-2) := by
  have id : lane104_507∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_507 := by simp [room96,lane104_507];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_507.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_507];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_507,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_35 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-5,s-4) := by
  have id : lane104_103∈topBook104.toList := by decide
  have room : room96 n (s-4,s-5) lane104_103 := by simp [room96,lane104_103];omega
  have pay : 2*((s-4,s-5):P45).2+lane104_103.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_103];omega
  have got := topWin104 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_103,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_36 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-5,s-3) := by
  have id : lane96_427∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_427 := by simp [room96,lane96_427];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_427.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_427];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_427,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_37 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-5,s-2) := by
  have id : lane104_487∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_487 := by simp [room96,lane104_487];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_487.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_487];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_487,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_38 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-6) (s-2,s-5) := by
  have id : lane96_447∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_447 := by simp [room96,lane96_447];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_447.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_447];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_39 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-5) (s-6,s-4) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-4,s-6) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-4,s-6):P45).2+lane96_367.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_40 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-5) (s-6,s-2) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_365.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_41 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-5) (s-5,s-3) := by
  have id : lane96_111∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_111 := by simp [room96,lane96_111];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_111.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_111];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_111,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_42 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-5) (s-5,s-2) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_79.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_43 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-4) (s-6,s-3) := by
  have id : lane96_449∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_449 := by simp [room96,lane96_449];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_449.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_449];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_449,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_44 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-4) (s-6,s-1) := by
  have id : lane96_42∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_42 := by simp [room96,lane96_42];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_42.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_42];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_42,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_45 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-4) (s-5,s-1) := by
  have id : lane96_74∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_74 := by simp [room96,lane96_74];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_74.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_74];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_74,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_46 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-4) (s-3,s-7) := by
  have id : lane104_913∈topBook104.toList := by decide
  have room : room96 n (s-3,s-7) lane104_913 := by simp [room96,lane104_913];omega
  have pay : 2*((s-3,s-7):P45).2+lane104_913.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_913];omega
  have got := topWin104 (z:=(s-3,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_913,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_47 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-4) (s-2,s-7) := by
  have id : lane104_445∈topBook104.toList := by decide
  have room : room96 n (s-2,s-7) lane104_445 := by simp [room96,lane104_445];omega
  have pay : 2*((s-2,s-7):P45).2+lane104_445.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_445];omega
  have got := topWin104 (z:=(s-2,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_445,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_47

end OMA.S_oeis_a225551.NearWestRecovery
