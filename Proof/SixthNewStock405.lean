import SixthNewStock500
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_164 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-4,s-2) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_429.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_165 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-4,s) := by
  have id : lane104_115∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_115 := by simp [room96,lane104_115];omega
  have pay : 2*((s,s-4):P45).2+lane104_115.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_115];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_166 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-3,s) := by
  have id : lane104_165∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_165 := by simp [room96,lane104_165];omega
  have pay : 2*((s,s-3):P45).2+lane104_165.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_165];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_167 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-2) (s+5,s) (s+4,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s+4,s-2) (-3,0)) (add45 (s+4,s-2) (1,2)) (s+4,s-2) := by
    refine stepBridge102 (z:=(s+4,s-2)) (w:=(-3,0)) (q:=(1,2))
      (u:=(-2,0)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,0) (1,2)=[(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_43 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_168 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s-1,s-5) := by
  have id : lane104_557∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_557 := by simp [room96,lane104_557];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_557.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_557];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_557,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_169 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s-1,s-4) := by
  have id : lane104_495∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_495 := by simp [room96,lane104_495];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_495.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_495];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_495,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_170 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s-1,s-3) := by
  have id : lane104_497∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_497 := by simp [room96,lane104_497];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_497.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_497];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_497,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_171 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s,s-5) := by
  have id : lane96_461∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_461 := by simp [room96,lane96_461];omega
  have pay : 2*((s,s-5):P45).2+lane96_461.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_461];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_461,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_172 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s,s-4) := by
  have id : lane96_341∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_341 := by simp [room96,lane96_341];omega
  have pay : 2*((s,s-4):P45).2+lane96_341.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_341];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_341,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_173 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s,s-3) := by
  have id : lane96_343∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_343 := by simp [room96,lane96_343];omega
  have pay : 2*((s,s-3):P45).2+lane96_343.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_343];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_343,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_174 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s+1,s-5) := by
  have id : lane96_136∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_136 := by simp [room96,lane96_136];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_136.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_136];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_136,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_175 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s+1,s-4) := by
  have id : lane96_80∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_80 := by simp [room96,lane96_80];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_80.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_80];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_80,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_176 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s+1,s-3) := by
  have id : lane96_82∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_82 := by simp [room96,lane96_82];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_82.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_82];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_82,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_177 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s+2,s-4) := by
  have id : lane96_84∈topBook96.toList := by decide
  have room : room96 n (s+2,s-4) lane96_84 := by simp [room96,lane96_84];omega
  have pay : 2*((s+2,s-4):P45).2+lane96_84.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_84];omega
  have got := topWin96 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_84,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_178 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s-1) (s+5,s-2) (s+2,s-3) := by
  have id : lane96_108∈topBook96.toList := by decide
  have room : room96 n (s+2,s-3) lane96_108 := by simp [room96,lane96_108];omega
  have pay : 2*((s+2,s-3):P45).2+lane96_108.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_108];omega
  have got := topWin96 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_108,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_178

end OMA.S_oeis_a225551.NearWestRecovery
