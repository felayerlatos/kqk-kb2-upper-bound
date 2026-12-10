import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_168 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+6,s-5) (s+2,s-4) := by
  have id : lane104_579∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_579 := by simp [room96,lane104_579];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_579.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_579];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_579,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_169 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+6,s-5) (s+2,s-3) := by
  have id : lane104_581∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_581 := by simp [room96,lane104_581];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_581.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_581];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_581,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_170 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+6,s-5) (s+3,s-3) := by
  have id : lane96_336∈topBook96.toList := by decide
  have room : room96 n (s+3,s-3) lane96_336 := by simp [room96,lane96_336];omega
  have pay : 2*((s+3,s-3):P45).2+lane96_336.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_336];omega
  have got := topWin96 (z:=(s+3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_336,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_171 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+6,s-5) (s+4,s-4) := by
  have id : lane104_512∈topBook104.toList := by decide
  have room : room96 n (s+4,s-4) lane104_512 := by simp [room96,lane104_512];omega
  have pay : 2*((s+4,s-4):P45).2+lane104_512.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_512];omega
  have got := topWin104 (z:=(s+4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_512,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_172 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+7,s-6) (s+3,s-5) := by
  have id : lane104_672∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_672 := by simp [room96,lane104_672];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_672.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_672];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_672,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_173 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+7,s-6) (s+3,s-4) := by
  have id : lane104_546∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_546 := by simp [room96,lane104_546];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_546.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_546];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_546,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_174 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+7,s-6) (s+3,s-3) := by
  have id : lane104_684∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_684 := by simp [room96,lane104_684];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_684.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_684];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_684,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_175 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+7,s-6) (s+4,s-5) := by
  have id : lane96_164∈topBook96.toList := by decide
  have room : room96 n (s+4,s-5) lane96_164 := by simp [room96,lane96_164];omega
  have pay : 2*((s+4,s-5):P45).2+lane96_164.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_164];omega
  have got := topWin96 (z:=(s+4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_164,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_176 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+7,s-6) (s+5,s-5) := by
  have id : lane104_690∈topBook104.toList := by decide
  have room : room96 n (s+5,s-5) lane104_690 := by simp [room96,lane104_690];omega
  have pay : 2*((s+5,s-5):P45).2+lane104_690.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_690];omega
  have got := topWin104 (z:=(s+5,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_690,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_177 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+3,s-1) (s+7,s-6) (s+5,s-3) := by
  have id : lane104_700∈topBook104.toList := by decide
  have room : room96 n (s+5,s-3) lane104_700 := by simp [room96,lane104_700];omega
  have pay : 2*((s+5,s-3):P45).2+lane104_700.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_700];omega
  have got := topWin104 (z:=(s+5,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_700,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_178 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+4,s-1) (s+2,s-4) (s+5,s-3) := by
  have id : lane104_529∈topBook104.toList := by decide
  have room : room96 n (s-3,s-3) lane104_529 := by simp [room96,lane104_529];omega
  have pay : 2*((s-3,s-3):P45).2+lane104_529.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_529];omega
  have got := topWin104 (z:=(s-3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert DeepArrival.FileMirror.rotateWin (swapWin got) using 1 <;>
    (try simp [add45,lane104_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_178

end OMA.S_oeis_a225551.SolUpper105
