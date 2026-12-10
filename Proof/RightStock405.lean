import RightStock503
import RightStock504
import RightStock505
import RightStock506
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_409 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-4) (s-7,s-2) := by
  have id : lane96_561∈topBook96.toList := by decide
  have room : room96 n (s-2,s-7) lane96_561 := by simp [room96,lane96_561];omega
  have pay : 2*((s-2,s-7):P45).2+lane96_561.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_561];omega
  have got := topWin96 (z:=(s-2,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_561,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_410 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-4) (s-6,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_547.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_411 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-4) (s-6,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_537.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_412 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-4) (s-5,s-2) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_539.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_413 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-4) (s-5,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_543.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_414 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-3) (s-6,s-2) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_243.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_415 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-2) (s-7,s-1) := by
  have id : lane96_229∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_229 := by simp [room96,lane96_229];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_229.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_229];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_229,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_416 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-4,s-2) (s-7,s) := by
  have id : lane96_227∈topBook96.toList := by decide
  have room : room96 n (s,s-7) lane96_227 := by simp [room96,lane96_227];omega
  have pay : 2*((s,s-7):P45).2+lane96_227.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_227];omega
  have got := topWin96 (z:=(s,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_417 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-5) (s-5,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-5,s-4) (0,5)) (add45 (s-5,s-4) (2,-1)) (s-5,s-4) := by
    refine stepBridge102 (z:=(s-5,s-4)) (w:=(0,5)) (q:=(2,-1))
      (u:=(1,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_176 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_180 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_177 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_418 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-5) (s-5,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-5,s-2) (0,3)) (add45 (s-5,s-2) (2,-3)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(0,3)) (q:=(2,-3))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_146 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_419 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-5) (s-4,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-2) (-1,3)) (add45 (s-4,s-2) (1,-3)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(-1,3)) (q:=(1,-3))
      (u:=(0,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-3)=[(-1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_179 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_180 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_420 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-3) (s-6,s-2) := by
  have id : lane96_603∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_603 := by simp [room96,lane96_603];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_603.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_603];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_603,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_421 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-3) (s-6,s-1) := by
  have id : lane96_589∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_589 := by simp [room96,lane96_589];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_589.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_589];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_589,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_422 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-3) (s-5,s-2) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_541.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_423 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-3) (s-4,s-1) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-1) (-1,2)) (add45 (s-4,s-1) (1,-2)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(-1,2)) (q:=(1,-2))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_190 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_424 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+1) (s-3,s-2) (s-6,s-1) := by
  have id : lane96_237∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_237 := by simp [room96,lane96_237];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_237.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_237];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_425 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+2) (s-3,s-2) (s-6,s-1) := by
  have id : lane96_603∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_603 := by simp [room96,lane96_603];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_603.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_603];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_603,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_426 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+2) (s-3,s-2) (s-6,s) := by
  have id : lane96_589∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_589 := by simp [room96,lane96_589];omega
  have pay : 2*((s,s-6):P45).2+lane96_589.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_589];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_589,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_427 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+2) (s-3,s-2) (s-4,s) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s) (-1,2)) (add45 (s-4,s) (1,-2)) (s-4,s) := by
    refine stepBridge102 (z:=(s-4,s)) (w:=(-1,2)) (q:=(1,-2))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_199 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_428 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-5,s+2) (s-3,s-1) (s-6,s) := by
  have id : lane96_237∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_237 := by simp [room96,lane96_237];omega
  have pay : 2*((s,s-6):P45).2+lane96_237.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_237];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_429 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s-1) (s-2,s-6) (s-4,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-3) (0,2)) (add45 (s-4,s-3) (2,-3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,2)) (q:=(2,-3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_164 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_430 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s-1) (s-2,s-6) (s-3,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-3,s-4) (-1,3)) (add45 (s-3,s-4) (1,-2)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(-1,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_159 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_431 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s) (s-4,s-6) (s-6,s-3) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_529.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_432 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s) (s-4,s-6) (s-6,s-2) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_571.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_432

end OMA.S_oeis_a225551.NearWestRecovery
