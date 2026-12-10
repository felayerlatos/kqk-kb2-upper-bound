import U102Bridge
import U104ZoneTop
import U106High300

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_145 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-3,s-4) (s-5,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_547.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_146 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-3,s-4) (s-5,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_537.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_147 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-3,s-4) (s-4,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_543.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_148 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s-3) (s-4,s-2) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_541.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_149 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s-2) (s-5,s-1) := by
  have id : lane96_237∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_237 := by simp [room96,lane96_237];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_237.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_237];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_150 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s) (s-2,s-5) (s-4,s-4) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-4,s-4) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-4,s-4):P45).2+lane96_547.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-4,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_151 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s) (s-2,s-5) (s-4,s-2) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_537.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_152 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s) (s-2,s-5) (s-3,s-2) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_543.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_153 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s) (s-1,s-4) (s-3,s-3) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_541.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_154 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-2,s-3) (s-4,s-2) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_243.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_155 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-2,s-2) (s-5,s-1) := by
  have id : lane96_229∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_229 := by simp [room96,lane96_229];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_229.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_229];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_229,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_156 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-2,s-2) (s-5,s) := by
  have id : lane96_227∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_227 := by simp [room96,lane96_227];omega
  have pay : 2*((s,s-5):P45).2+lane96_227.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_227];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_157 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-1,s-3) (s-3,s-2) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_541.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_158 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-4) (s-4,s-3) := by
  have id : lane96_565∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_565 := by simp [room96,lane96_565];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_565.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_565];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_565,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_159 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-4) (s-4,s-2) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_561.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_160 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-4) (s-3,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_547.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_161 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-4) (s-3,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_537.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_162 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-4) (s-2,s-2) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-2,s-2) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-2,s-2):P45).2+lane96_539.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-2,s-2)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_163 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-4) (s-2,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-2) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-2):P45).2+lane96_543.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-2)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_164 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-2) (s-4,s-1) := by
  have id : lane96_229∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_229 := by simp [room96,lane96_229];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_229.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_229];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_229,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_165 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-1,s-2) (s-4,s) := by
  have id : lane96_227∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_227 := by simp [room96,lane96_227];omega
  have pay : 2*((s,s-4):P45).2+lane96_227.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_227];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_166 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+3,s) (s-1,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-3) (0,3)) (add45 (s-1,s-3) (4,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,3)) (q:=(4,3))
      (u:=(0,2)) (v:=(4,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (4,3)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_119 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_120 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_118 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_167 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+3,s) (s-1,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-2) (0,2)) (add45 (s-1,s-2) (4,2)) (s-1,s-2) := by
    refine stepBridge102 (z:=(s-1,s-2)) (w:=(0,2)) (q:=(4,2))
      (u:=(0,2)) (v:=(4,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (4,0)=[(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_131 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_133 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_130 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_168 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+3,s) (s,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-2) (-1,2)) (add45 (s,s-2) (3,2)) (s,s-2) := by
    refine stepBridge102 (z:=(s,s-2)) (w:=(-1,2)) (q:=(3,2))
      (u:=(-1,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_129 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_128 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms high106_168

end OMA.S_oeis_a225551.SolUpper106
