import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_120 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-3) (s,s-5) := by
  have id : lane104_351∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_351 := by simp [room96,lane104_351];omega
  have pay : 2*((s,s-5):P45).2+lane104_351.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_351];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_351,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_121 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-3) (s,s-4) := by
  have id : lane104_331∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_331 := by simp [room96,lane104_331];omega
  have pay : 2*((s,s-4):P45).2+lane104_331.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_331];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_331,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_122 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-2) (s-2,s-5) := by
  have id : lane104_437∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_437 := by simp [room96,lane104_437];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_437.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_437];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_437,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_123 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-2) (s-1,s-5) := by
  have id : lane104_143∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_143 := by simp [room96,lane104_143];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_143.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_143];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_143,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_124 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-2) (s-1,s-3) := by
  have id : lane96_111∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_111 := by simp [room96,lane96_111];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_111.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_111];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_111,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_125 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s,s-2) (s+1,s-4) := by
  have id : lane104_53∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_53 := by simp [room96,lane104_53];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_53.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_53];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_53,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_126 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s,s-2) (s+3,s-4) := by
  have id : lane104_1026∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_1026 := by simp [room96,lane104_1026];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_1026.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_1026];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1026,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_127 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s,s-2) (s+3,s-3) := by
  have id : lane104_1028∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_1028 := by simp [room96,lane104_1028];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_1028.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_1028];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1028,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_128 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-4,s-2) (s-3,s-4) := by
  have id : lane96_271∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_271 := by simp [room96,lane96_271];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_271.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_271];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_271,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_129 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-4,s-2) (s-1,s-4) := by
  have id : lane104_161∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_161 := by simp [room96,lane104_161];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_161.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_161];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_161,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_130 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-4,s-2) (s-1,s-3) := by
  have id : lane104_327∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_327 := by simp [room96,lane104_327];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_327.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_327];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_327,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_131 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-3,s-4) (s-2,s-6) := by
  have id : lane104_723∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_723 := by simp [room96,lane104_723];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_723.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_723];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_723,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_132 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-3,s-4) (s,s-6) := by
  have id : lane104_147∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_147 := by simp [room96,lane104_147];omega
  have pay : 2*((s,s-6):P45).2+lane104_147.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_147];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_147,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_133 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-3,s-4) (s,s-5) := by
  have id : lane104_171∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_171 := by simp [room96,lane104_171];omega
  have pay : 2*((s,s-5):P45).2+lane104_171.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_171];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_171,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_134 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-3,s-2) (s-2,s-5) := by
  have id : lane104_167∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_167 := by simp [room96,lane104_167];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_167.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_167];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_167,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_135 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-3,s-2) (s-1,s-5) := by
  have id : lane104_3∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_3 := by simp [room96,lane104_3];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_3.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_3];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_3,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_136 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s-3,s-2) (s-1,s-3) := by
  have id : lane104_103∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_103 := by simp [room96,lane104_103];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_103.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_103];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_103,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_137 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s-2,s) (s-1,s-2) := by
  have id : lane104_831∈topBook104.toList := by decide
  have room : room96 n (s-1,s-2) lane104_831 := by simp [room96,lane104_831];omega
  have pay : 2*((s-1,s-2):P45).2+lane104_831.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_831];omega
  have got := topWin104 (z:=(s-1,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_831,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_138 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s,s) (s+1,s-4) := by
  have id : lane104_233∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_233 := by simp [room96,lane104_233];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_233.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_233];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_233,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_139 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s,s) (s+1,s-3) := by
  have id : lane104_597∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_597 := by simp [room96,lane104_597];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_597.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_597];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_597,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_140 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s,s) (s+2,s-4) := by
  have id : lane104_543∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_543 := by simp [room96,lane104_543];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_543.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_543];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_141 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s,s) (s+2,s-3) := by
  have id : lane104_545∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_545 := by simp [room96,lane104_545];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_545.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_545];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_545,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_142 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s,s) (s+3,s-4) := by
  have id : lane104_56∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_56 := by simp [room96,lane104_56];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_56.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_56];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_56,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_143 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+1,s-3) (s+2,s-5) := by
  have id : lane104_93∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_93 := by simp [room96,lane104_93];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_93.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_93];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_93,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_143

end OMA.S_oeis_a225551.SolUpper105
