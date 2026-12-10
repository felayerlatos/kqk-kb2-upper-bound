import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_51 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+3,s-4) (s,s-6) := by
  have id : lane104_474∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_474 := by simp [room96,lane104_474];omega
  have pay : 2*((s,s-6):P45).2+lane104_474.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_474];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_474,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_52 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+3,s-4) (s+1,s-5) := by
  have id : lane104_476∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_476 := by simp [room96,lane104_476];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_476.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_476];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_476,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_53 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-3,s-4) := by
  have id : lane96_113∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_113 := by simp [room96,lane96_113];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_113.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_113];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_113,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_54 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-1,s-4) := by
  have id : lane96_85∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_85 := by simp [room96,lane96_85];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_85.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_85];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_55 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-1,s-3) := by
  have id : lane96_109∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_109 := by simp [room96,lane96_109];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_109.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_109];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_109,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_56 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-6) := by
  have id : lane104_455∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_455 := by simp [room96,lane104_455];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_455.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_455];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_455,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_57 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-5) := by
  have id : lane104_459∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_459 := by simp [room96,lane104_459];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_459.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_459];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_459,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_58 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-4) := by
  have id : lane104_345∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_345 := by simp [room96,lane104_345];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_345.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_345];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_345,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_59 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-1,s-6) := by
  have id : lane104_447∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_447 := by simp [room96,lane104_447];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_447.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_447];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_60 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-6) := by
  have id : lane104_355∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_355 := by simp [room96,lane104_355];omega
  have pay : 2*((s,s-6):P45).2+lane104_355.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_355];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_355,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_61 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-4) := by
  have id : lane104_227∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_227 := by simp [room96,lane104_227];omega
  have pay : 2*((s,s-4):P45).2+lane104_227.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_227];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_62 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-3) := by
  have id : lane104_335∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_335 := by simp [room96,lane104_335];omega
  have pay : 2*((s,s-3):P45).2+lane104_335.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_335];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_335,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_63 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+2,s-3) (s-3,s-5) := by
  have id : lane104_777∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_777 := by simp [room96,lane104_777];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_777.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_777];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_777,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_64 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+2,s-3) (s-3,s-4) := by
  have id : lane104_779∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_779 := by simp [room96,lane104_779];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_779.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_779];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_779,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_65 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+2,s-3) (s-2,s-5) := by
  have id : lane104_413∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_413 := by simp [room96,lane104_413];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_413.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_413];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_413,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_66 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+2,s-3) (s-1,s-5) := by
  have id : lane104_237∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_237 := by simp [room96,lane104_237];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_237.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_237];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_67 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+2,s-3) (s-1,s-4) := by
  have id : lane96_177∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_177 := by simp [room96,lane96_177];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_177.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_177];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_177,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms high106_67

end OMA.S_oeis_a225551.SolUpper106
