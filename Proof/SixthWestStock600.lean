import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_0 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s-2) (s-1,s-5) (s-4,s-4) := by
  have id : lane104_529∈topBook104.toList := by decide
  have room : room96 n (s-4,s-4) lane104_529 := by simp [room96,lane104_529];omega
  have pay : 2*((s-4,s-4):P45).2+lane104_529.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_529];omega
  have got := topWin104 (z:=(s-4,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_1 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-4,s-6) := by
  have id : lane104_691∈topBook104.toList := by decide
  have room : room96 n (s-4,s-6) lane104_691 := by simp [room96,lane104_691];omega
  have pay : 2*((s-4,s-6):P45).2+lane104_691.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_691];omega
  have got := topWin104 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_691,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_2 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-4,s-4) := by
  have id : lane104_701∈topBook104.toList := by decide
  have room : room96 n (s-4,s-4) lane104_701 := by simp [room96,lane104_701];omega
  have pay : 2*((s-4,s-4):P45).2+lane104_701.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_701];omega
  have got := topWin104 (z:=(s-4,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_701,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_3 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-3,s-6) := by
  have id : lane96_165∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_165 := by simp [room96,lane96_165];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_165.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_165];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_4 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-6) := by
  have id : lane104_673∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_673 := by simp [room96,lane104_673];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_673.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_673];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_673,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_5 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-5) := by
  have id : lane104_547∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_547 := by simp [room96,lane104_547];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_547.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_547];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_6 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-4) := by
  have id : lane104_685∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_685 := by simp [room96,lane104_685];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_685.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_685];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_685,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_7 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-6) (s-4,s-5) := by
  have id : lane96_425∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_425 := by simp [room96,lane96_425];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_425.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_425];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_425,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_8 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-6) (s-3,s-4) := by
  have id : lane104_571∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_571 := by simp [room96,lane104_571];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_571.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_571];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_9 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-6) (s-2,s-5) := by
  have id : lane104_553∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_553 := by simp [room96,lane104_553];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_553.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_553];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_553,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_10 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-6) (s-2,s-4) := by
  have id : lane104_679∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_679 := by simp [room96,lane104_679];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_679.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_679];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_679,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_11 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-5) (s-4,s-4) := by
  have id : lane104_605∈topBook104.toList := by decide
  have room : room96 n (s-4,s-4) lane104_605 := by simp [room96,lane104_605];omega
  have pay : 2*((s-4,s-4):P45).2+lane104_605.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_605];omega
  have got := topWin104 (z:=(s-4,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_605,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_12 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-5) (s-2,s-4) := by
  have id : lane96_53∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_53 := by simp [room96,lane96_53];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_53.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_53];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_53,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_13 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-5,s-6) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-5,s-6) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-5,s-6):P45).2+lane96_429.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-5,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_14 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-5,s-2) := by
  have id : lane96_447∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_447 := by simp [room96,lane96_447];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_447.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_447];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_15 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-4,s-5) := by
  have id : lane104_103∈topBook104.toList := by decide
  have room : room96 n (s-4,s-5) lane104_103 := by simp [room96,lane104_103];omega
  have pay : 2*((s-4,s-5):P45).2+lane104_103.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_103];omega
  have got := topWin104 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_103,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_16 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-3,s-6) := by
  have id : lane96_285∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_285 := by simp [room96,lane96_285];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_285.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_285];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_285,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_17 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-3,s-5) := by
  have id : lane96_427∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_427 := by simp [room96,lane96_427];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_427.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_427];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_427,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_18 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-2,s-6) := by
  have id : lane104_507∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_507 := by simp [room96,lane104_507];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_507.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_507];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_507,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_19 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-4) (s-2,s-5) := by
  have id : lane104_487∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_487 := by simp [room96,lane104_487];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_487.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_487];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_487,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_20 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-3,s-5) := by
  have id : lane104_513∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_513 := by simp [room96,lane104_513];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_513.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_513];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_513,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_21 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-2,s-4) := by
  have id : lane96_337∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_337 := by simp [room96,lane96_337];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_337.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_337];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_337,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_22 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-1,s-5) := by
  have id : lane104_578∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_578 := by simp [room96,lane104_578];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_578.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_578];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_578,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_23 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-1,s-4) := by
  have id : lane104_580∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_580 := by simp [room96,lane104_580];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_580.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_580];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_580,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_23

end OMA.S_oeis_a225551.NearWestRecovery
