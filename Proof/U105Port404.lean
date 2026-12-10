import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_96 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s-3) (s+1,s-4) := by
  have id : lane96_338∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_338 := by simp [room96,lane96_338];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_338.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_338];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_338,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_97 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-2,s-4) := by
  have id : lane104_269∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_269 := by simp [room96,lane104_269];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_269.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_269];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_269,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_98 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-2,s-3) := by
  have id : lane104_531∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_531 := by simp [room96,lane104_531];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_531.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_531];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_531,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_99 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-2,s-2) := by
  have id : lane104_527∈topBook104.toList := by decide
  have room : room96 n (s-2,s-2) lane104_527 := by simp [room96,lane104_527];omega
  have pay : 2*((s-2,s-2):P45).2+lane104_527.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_527];omega
  have got := topWin104 (z:=(s-2,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_527,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_100 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-1,s-4) := by
  have id : lane104_135∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_135 := by simp [room96,lane104_135];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_135.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_135];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_135,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_101 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-1,s-3) := by
  have id : lane104_517∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_517 := by simp [room96,lane104_517];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_517.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_517];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_517,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_102 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-1,s-1) (s,s-4) := by
  have id : lane96_35∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_35 := by simp [room96,lane96_35];omega
  have pay : 2*((s,s-4):P45).2+lane96_35.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_35];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_35,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_103 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-1,s-1) (s+1,s-4) := by
  have id : lane96_54∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_54 := by simp [room96,lane96_54];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_54.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_54];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_54,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_104 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-3) (s-3,s-5) := by
  have id : lane104_865∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_865 := by simp [room96,lane104_865];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_865.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_865];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_865,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_105 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-3) (s-3,s-4) := by
  have id : lane104_867∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_867 := by simp [room96,lane104_867];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_867.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_867];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_867,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_106 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-3) (s-2,s-5) := by
  have id : lane104_399∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_399 := by simp [room96,lane104_399];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_399.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_399];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_399,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_107 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-3) (s-1,s-5) := by
  have id : lane104_755∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_755 := by simp [room96,lane104_755];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_755.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_755];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_755,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_108 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-3) (s-1,s-4) := by
  have id : lane104_387∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_387 := by simp [room96,lane104_387];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_387.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_387];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_387,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_109 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-2,s-4) := by
  have id : lane96_107∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_107 := by simp [room96,lane96_107];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_107.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_107];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_107,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_110 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-2,s-3) := by
  have id : lane104_847∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_847 := by simp [room96,lane104_847];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_847.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_847];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_847,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_111 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-1,s-4) := by
  have id : lane104_247∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_247 := by simp [room96,lane104_247];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_247.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_247];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_247,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_112 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-1,s-3) := by
  have id : lane104_249∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_249 := by simp [room96,lane104_249];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_249.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_249];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_249,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_113 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s,s-4) := by
  have id : lane104_226∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_226 := by simp [room96,lane104_226];omega
  have pay : 2*((s,s-4):P45).2+lane104_226.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_226];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_226,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_114 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s,s-3) := by
  have id : lane104_334∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_334 := by simp [room96,lane104_334];omega
  have pay : 2*((s,s-3):P45).2+lane104_334.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_334];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_334,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_115 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s+1,s-3) := by
  have id : lane104_250∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_250 := by simp [room96,lane104_250];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_250.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_250];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_250,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_116 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-4,s-2) (s-3,s-5) := by
  have id : lane104_167∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_167 := by simp [room96,lane104_167];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_167.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_167];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_167,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_117 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-4,s-2) (s-2,s-5) := by
  have id : lane104_3∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_3 := by simp [room96,lane104_3];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_3.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_3];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_3,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_118 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-4,s-2) (s-2,s-3) := by
  have id : lane104_103∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_103 := by simp [room96,lane104_103];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_103.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_103];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_103,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_119 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s-3,s-3) (s-2,s-5) := by
  have id : lane104_659∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_659 := by simp [room96,lane104_659];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_659.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_659];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_659,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_119

end OMA.S_oeis_a225551.SolUpper105
