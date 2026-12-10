import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_24 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-6,s-5) (s-3,s-1) := by
  have id : lane104_685∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_685 := by simp [room96,lane104_685];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_685.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_685];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_685,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_25 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-6) (s-3,s-5) := by
  have id : lane104_691∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_691 := by simp [room96,lane104_691];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_691.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_691];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_691,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_26 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-6) (s-3,s-3) := by
  have id : lane104_701∈topBook104.toList := by decide
  have room : room96 n (s-3,s-3) lane104_701 := by simp [room96,lane104_701];omega
  have pay : 2*((s-3,s-3):P45).2+lane104_701.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_701];omega
  have got := topWin104 (z:=(s-3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_701,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_27 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-6) (s-2,s-5) := by
  have id : lane96_165∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_165 := by simp [room96,lane96_165];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_165.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_165];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_28 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-6) (s-1,s-5) := by
  have id : lane104_673∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_673 := by simp [room96,lane104_673];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_673.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_673];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_673,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_29 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-6) (s-1,s-4) := by
  have id : lane104_547∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_547 := by simp [room96,lane104_547];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_547.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_547];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_30 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-6) (s-1,s-3) := by
  have id : lane104_685∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_685 := by simp [room96,lane104_685];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_685.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_685];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_685,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_31 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-5) (s-3,s-4) := by
  have id : lane96_425∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_425 := by simp [room96,lane96_425];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_425.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_425];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_425,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_32 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-5) (s-3,s-2) := by
  have id : lane104_571∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_571 := by simp [room96,lane104_571];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_571.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_571];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_33 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-5) (s-2,s-4) := by
  have id : lane96_51∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_51 := by simp [room96,lane96_51];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_51.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_51];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_51,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_34 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-5) (s-2,s-3) := by
  have id : lane104_571∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_571 := by simp [room96,lane104_571];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_571.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_571];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_35 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-5) (s-1,s-4) := by
  have id : lane104_553∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_553 := by simp [room96,lane104_553];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_553.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_553];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_553,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_36 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-5) (s-1,s-3) := by
  have id : lane104_679∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_679 := by simp [room96,lane104_679];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_679.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_679];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_679,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_37 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-3) (s-4,s-5) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_429.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_38 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-3) (s-4,s-1) := by
  have id : lane96_447∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_447 := by simp [room96,lane96_447];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_447.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_447];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_39 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-3) (s-2,s-5) := by
  have id : lane96_285∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_285 := by simp [room96,lane96_285];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_285.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_285];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_285,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_40 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-5,s-3) (s-2,s-4) := by
  have id : lane96_427∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_427 := by simp [room96,lane96_427];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_427.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_427];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_427,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_41 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-5) (s-2,s-4) := by
  have id : lane104_513∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_513 := by simp [room96,lane104_513];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_513.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_513];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_513,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_42 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-5) (s-1,s-4) := by
  have id : lane104_585∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_585 := by simp [room96,lane104_585];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_585.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_585];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_585,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_43 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-5) (s-1,s-3) := by
  have id : lane96_337∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_337 := by simp [room96,lane96_337];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_337.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_337];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_337,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_44 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-5) (s,s-4) := by
  have id : lane104_578∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_578 := by simp [room96,lane104_578];omega
  have pay : 2*((s,s-4):P45).2+lane104_578.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_578];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_578,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_45 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-5) (s,s-3) := by
  have id : lane104_580∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_580 := by simp [room96,lane104_580];omega
  have pay : 2*((s,s-3):P45).2+lane104_580.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_580];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_580,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_46 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-4) (s-3,s-6) := by
  have id : lane104_659∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_659 := by simp [room96,lane104_659];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_659.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_659];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_659,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_47 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-4) (s-2,s-5) := by
  have id : lane104_347∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_347 := by simp [room96,lane104_347];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_347.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_347];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_347,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_47

end OMA.S_oeis_a225551.SolUpper105
