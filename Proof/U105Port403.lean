import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_72 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-4,s-2) (s-1,s-4) := by
  have id : lane104_263∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_263 := by simp [room96,lane104_263];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_263.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_263];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_263,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_73 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-4,s-2) (s-1,s-3) := by
  have id : lane104_265∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_265 := by simp [room96,lane104_265];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_265.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_265];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_265,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_74 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-3,s-5) (s-5,s-4) := by
  have id : lane96_271∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_271 := by simp [room96,lane96_271];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_271.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_271];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_271,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_75 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-3,s-5) (s-5,s-2) := by
  have id : lane96_593∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_593 := by simp [room96,lane96_593];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_593.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_593];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_593,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_76 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-3,s-5) (s-4,s-2) := by
  have id : lane96_595∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_595 := by simp [room96,lane96_595];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_595.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_595];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_595,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_77 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+2,s-1) (s-1,s-5) := by
  have id : lane96_61∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_61 := by simp [room96,lane96_61];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_61.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_61];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_61,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_78 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+2,s-1) (s,s-5) := by
  have id : lane96_30∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_30 := by simp [room96,lane96_30];omega
  have pay : 2*((s,s-5):P45).2+lane96_30.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_30];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_30,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_79 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+2,s-1) (s,s-4) := by
  have id : lane96_36∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_36 := by simp [room96,lane96_36];omega
  have pay : 2*((s,s-4):P45).2+lane96_36.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_36];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_36,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_80 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+2,s-1) (s+1,s-5) := by
  have id : lane96_38∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_38 := by simp [room96,lane96_38];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_38.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_38];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_38,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_81 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+2,s-1) (s+1,s-4) := by
  have id : lane96_56∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_56 := by simp [room96,lane96_56];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_56.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_56];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_56,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_82 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s-1,s-5) := by
  have id : lane96_119∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_119 := by simp [room96,lane96_119];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_119.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_119];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_119,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_83 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s,s-5) := by
  have id : lane96_732∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_732 := by simp [room96,lane96_732];omega
  have pay : 2*((s,s-5):P45).2+lane96_732.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_732];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_732,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_84 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s+1,s-5) := by
  have id : lane96_734∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_734 := by simp [room96,lane96_734];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_734.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_734];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_734,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_85 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s+1,s-4) := by
  have id : lane96_738∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_738 := by simp [room96,lane96_738];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_738.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_738];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_738,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_86 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-4,s-4) (s-3,s-6) := by
  have id : lane104_697∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_697 := by simp [room96,lane104_697];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_697.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_697];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_697,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_87 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-4,s-4) (s-2,s-3) := by
  have id : lane104_569∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_569 := by simp [room96,lane104_569];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_569.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_569];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_569,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_88 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-4,s-4) (s-1,s-6) := by
  have id : lane104_475∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_475 := by simp [room96,lane104_475];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_475.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_475];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_475,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_89 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-4,s-4) (s-1,s-5) := by
  have id : lane104_695∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_695 := by simp [room96,lane104_695];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_695.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_695];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_695,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_90 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-4,s-4) (s,s-3) := by
  have id : lane96_53∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_53 := by simp [room96,lane96_53];omega
  have pay : 2*((s,s-3):P45).2+lane96_53.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_53];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_53,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_91 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s-3) (s-2,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_367.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_92 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s-3) (s-1,s-4) := by
  have id : lane96_111∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_111 := by simp [room96,lane96_111];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_111.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_111];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_111,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_93 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s-3) (s,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s,s-5):P45).2+lane96_365.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_94 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s-3) (s,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s,s-4):P45).2+lane96_79.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_95 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s-3) (s+1,s-5) := by
  have id : lane96_456∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_456 := by simp [room96,lane96_456];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_456.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_456];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_456,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_95

end OMA.S_oeis_a225551.SolUpper105
