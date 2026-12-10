import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_144 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+1,s-3) (s+3,s-4) := by
  have id : lane104_50∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_50 := by simp [room96,lane104_50];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_50.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_50];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_50,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_145 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+1,s-3) (s+4,s-5) := by
  have id : lane104_112∈topBook104.toList := by decide
  have room : room96 n (s+4,s-5) lane104_112 := by simp [room96,lane104_112];omega
  have pay : 2*((s+4,s-5):P45).2+lane104_112.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_112];omega
  have got := topWin104 (z:=(s+4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_112,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_146 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+1,s-3) (s+4,s-4) := by
  have id : lane104_66∈topBook104.toList := by decide
  have room : room96 n (s+4,s-4) lane104_66 := by simp [room96,lane104_66];omega
  have pay : 2*((s+4,s-4):P45).2+lane104_66.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_66];omega
  have got := topWin104 (z:=(s+4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_66,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_147 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+1,s-3) (s+5,s-5) := by
  have id : lane104_100∈topBook104.toList := by decide
  have room : room96 n (s+5,s-5) lane104_100 := by simp [room96,lane104_100];omega
  have pay : 2*((s+5,s-5):P45).2+lane104_100.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_100];omega
  have got := topWin104 (z:=(s+5,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_100,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_148 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+1,s-3) (s+5,s-4) := by
  have id : lane104_158∈topBook104.toList := by decide
  have room : room96 n (s+5,s-4) lane104_158 := by simp [room96,lane104_158];omega
  have pay : 2*((s+5,s-4):P45).2+lane104_158.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_158];omega
  have got := topWin104 (z:=(s+5,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_158,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_149 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+3,s-5) (s+1,s-4) := by
  have id : lane96_199∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_199 := by simp [room96,lane96_199];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_199.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_199];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_199,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_150 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+4,s) (s+2,s-4) := by
  have id : lane104_408∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_408 := by simp [room96,lane104_408];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_408.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_408];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_408,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_151 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+4,s) (s+2,s-3) := by
  have id : lane104_544∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_544 := by simp [room96,lane104_544];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_544.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_544];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_544,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_152 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+4,s) (s+3,s-4) := by
  have id : lane104_232∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_232 := by simp [room96,lane104_232];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_232.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_232];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_232,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_153 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s) (s+3,s-4) := by
  have id : lane104_134∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_134 := by simp [room96,lane104_134];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_134.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_134];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_134,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_154 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s) (s+3,s-3) := by
  have id : lane104_516∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_516 := by simp [room96,lane104_516];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_516.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_516];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_516,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_155 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s) (s+4,s-4) := by
  have id : lane104_268∈topBook104.toList := by decide
  have room : room96 n (s+4,s-4) lane104_268 := by simp [room96,lane104_268];omega
  have pay : 2*((s+4,s-4):P45).2+lane104_268.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_268];omega
  have got := topWin104 (z:=(s+4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_268,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_156 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s) (s+4,s-3) := by
  have id : lane104_530∈topBook104.toList := by decide
  have room : room96 n (s+4,s-3) lane104_530 := by simp [room96,lane104_530];omega
  have pay : 2*((s+4,s-3):P45).2+lane104_530.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_530];omega
  have got := topWin104 (z:=(s+4,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_530,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_157 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s) (s+4,s-2) := by
  have id : lane104_526∈topBook104.toList := by decide
  have room : room96 n (s+4,s-2) lane104_526 := by simp [room96,lane104_526];omega
  have pay : 2*((s+4,s-2):P45).2+lane104_526.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_526];omega
  have got := topWin104 (z:=(s+4,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_526,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_158 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s) (s+5,s-2) (s+2,s-4) := by
  have id : lane96_364∈topBook96.toList := by decide
  have room : room96 n (s+2,s-4) lane96_364 := by simp [room96,lane96_364];omega
  have pay : 2*((s+2,s-4):P45).2+lane96_364.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_364];omega
  have got := topWin96 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_364,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_159 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s) (s+5,s-2) (s+2,s-3) := by
  have id : lane96_78∈topBook96.toList := by decide
  have room : room96 n (s+2,s-3) lane96_78 := by simp [room96,lane96_78];omega
  have pay : 2*((s+2,s-3):P45).2+lane96_78.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_78];omega
  have got := topWin96 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_78,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_160 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s) (s+5,s-2) (s+4,s-4) := by
  have id : lane96_366∈topBook96.toList := by decide
  have room : room96 n (s+4,s-4) lane96_366 := by simp [room96,lane96_366];omega
  have pay : 2*((s+4,s-4):P45).2+lane96_366.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_366];omega
  have got := topWin96 (z:=(s+4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_366,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_161 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-2) (s+1,s) (s+2,s-5) := by
  have id : lane104_837∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_837 := by simp [room96,lane104_837];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_837.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_837];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_837,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_162 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-2) (s+1,s) (s+3,s-5) := by
  have id : lane104_235∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_235 := by simp [room96,lane104_235];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_235.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_235];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_235,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_163 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-2) (s+1,s) (s+3,s-4) := by
  have id : lane104_835∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_835 := by simp [room96,lane104_835];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_835.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_835];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_835,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_164 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s-2,s-1) (s,s-2) := by
  have id : lane104_829∈topBook104.toList := by decide
  have room : room96 n (s,s-2) lane104_829 := by simp [room96,lane104_829];omega
  have pay : 2*((s,s-2):P45).2+lane104_829.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_829];omega
  have got := topWin104 (z:=(s,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_829,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_165 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s-2,s-1) (s+1,s-3) := by
  have id : lane104_253∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_253 := by simp [room96,lane104_253];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_253.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_253];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_253,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_166 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s-2,s-1) (s+2,s-3) := by
  have id : lane104_243∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_243 := by simp [room96,lane104_243];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_243.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_243];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_167 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+1,s-5) (s+3,s-4) := by
  have id : lane104_583∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_583 := by simp [room96,lane104_583];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_583.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_583];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_583,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_167

end OMA.S_oeis_a225551.SolUpper105
