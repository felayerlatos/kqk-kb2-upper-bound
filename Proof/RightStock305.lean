import RightStock408
import RightStock409
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_707 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-4) (s-4,s-1) := by
  have id : lane96_259∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_259 := by simp [room96,lane96_259];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_259.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_259];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_259,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_708 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-3) (s-6,s-2) := by
  have id : lane96_587∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_587 := by simp [room96,lane96_587];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_587.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_587];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_587,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_709 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-3) (s-6,s-1) := by
  have id : lane96_557∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_557 := by simp [room96,lane96_557];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_557.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_557];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_557,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_710 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-3) (s-4,s-1) := by
  have id : lane96_559∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_559 := by simp [room96,lane96_559];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_559.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_559];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_559,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_711 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-2) (s-6,s-1) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_211.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_712 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-2) (s-6,s) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-6):P45).2+lane96_115.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_713 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-1) (s-6,s) := by
  have id : lane96_129∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_129 := by simp [room96,lane96_129];omega
  have pay : 2*((s,s-6):P45).2+lane96_129.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_129];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_129,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_714 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-3,s-1) (s-6,s+1) := by
  have id : lane96_127∈topBook96.toList := by decide
  have room : room96 n (s+1,s-6) lane96_127 := by simp [room96,lane96_127];omega
  have pay : 2*((s+1,s-6):P45).2+lane96_127.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_127];omega
  have got := topWin96 (z:=(s+1,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_127,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_715 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-2,s-4) (s-4,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_547.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_716 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-2,s-4) (s-4,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_537.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_717 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-2,s-4) (s-3,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_543.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_718 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s-5) (s-3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-4) (0,5)) (add45 (s-3,s-4) (2,-1)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(0,5)) (q:=(2,-1))
      (u:=(0,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_509 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_506 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_505 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_719 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s-5) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (0,3)) (add45 (s-3,s-2) (2,-3)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(0,3)) (q:=(2,-3))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_516 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_514 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_513 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_720 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s-5) (s-3,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (2,-4)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(2,-4))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_517 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_721 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s-5) (s-2,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-2) (-1,3)) (add45 (s-2,s-2) (1,-3)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(-1,3)) (q:=(1,-3))
      (u:=(-1,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-3)=[(-1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_502 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_503 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_722 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s-3) (s-3,s-2) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_541.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_723 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s-2) (s-4,s-1) := by
  have id : lane96_237∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_237 := by simp [room96,lane96_237];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_237.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_237];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_724 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-2,s-6) (s-4,s-3) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_529.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_725 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-2,s-6) (s-4,s-2) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_571.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_726 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-2,s-6) (s-4,s-1) := by
  have id : lane96_523∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_523 := by simp [room96,lane96_523];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_523.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_523];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_727 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-2,s-6) (s-3,s-3) := by
  have id : lane96_535∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_535 := by simp [room96,lane96_535];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_535.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_535];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_535,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_728 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-1,s-5) (s-3,s-4) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-4,s-3) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-4,s-3):P45).2+lane96_547.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-4,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_729 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-1,s-5) (s-3,s-2) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_537.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_730 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s-1,s-5) (s-2,s-3) := by
  have id : lane96_539∈topBook96.toList := by decide
  have room : room96 n (s-3,s-2) lane96_539 := by simp [room96,lane96_539];omega
  have pay : 2*((s-3,s-2):P45).2+lane96_539.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_539];omega
  have got := topWin96 (z:=(s-3,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_539,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_730

end OMA.S_oeis_a225551.NearWestRecovery
