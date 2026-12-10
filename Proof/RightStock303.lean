import RightStock405
import RightStock406
import RightStock407
import RightStock408
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_659 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-2,s-4) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (-2,3)) (add45 (s-3,s-2) (1,-2)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(-2,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_457 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_660 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+2) (s-3,s-7) (s-5,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-1) (0,3)) (add45 (s-5,s-1) (2,-6)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(0,3)) (q:=(2,-6))
      (u:=(0,3)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_425 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_427 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_426 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_661 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+2) (s-3,s-7) (s-5,s) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s) (0,2)) (add45 (s-5,s) (2,-7)) (s-5,s) := by
    refine stepBridge102 (z:=(s-5,s)) (w:=(0,2)) (q:=(2,-7))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_428 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_662 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+2) (s-3,s-7) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (-1,3)) (add45 (s-4,s-1) (1,-6)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(-1,3)) (q:=(1,-6))
      (u:=(0,2)) (v:=(1,-6)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-6)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_470 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_471 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_469 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_663 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-3,s-7) (s-5,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-3) (1,3)) (add45 (s-5,s-3) (2,-4)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(1,3)) (q:=(2,-4))
      (u:=(1,3)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_431 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_434 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_433 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_432 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_664 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-3,s-7) (s-5,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-2) (1,2)) (add45 (s-5,s-2) (2,-5)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(1,2)) (q:=(2,-5))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_444 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_445 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_665 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-3,s-7) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (0,3)) (add45 (s-4,s-3) (1,-4)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,3)) (q:=(1,-4))
      (u:=(1,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-4)=[(-1,0),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_490 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_492 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_491 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_489 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_666 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s-6) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (0,3)) (add45 (s-4,s-3) (2,-3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,3)) (q:=(2,-3))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_443 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_441 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_440 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_667 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s-6) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (0,2)) (add45 (s-4,s-2) (2,-4)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(0,2)) (q:=(2,-4))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_459 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_668 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s-6) (s-3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-3) (-1,3)) (add45 (s-3,s-3) (1,-3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(-1,3)) (q:=(1,-3))
      (u:=(-1,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-3)=[(-1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_429 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_430 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_669 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s) (s-4,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-4) (0,4)) (add45 (s-4,s-4) (2,4)) (s-4,s-4) := by
    refine stepBridge102 (z:=(s-4,s-4)) (w:=(0,4)) (q:=(2,4))
      (u:=(0,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_452 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_454 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_453 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_670 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (0,3)) (add45 (s-4,s-3) (2,3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,3)) (q:=(2,3))
      (u:=(0,3)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_455 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_458 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_456 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_671 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s) (s-3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-4) (-1,4)) (add45 (s-3,s-4) (1,4)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(-1,4)) (q:=(1,4))
      (u:=(-1,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_451 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_450 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_449 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_672 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-2,s) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (-1,2)) (add45 (s-3,s-2) (1,2)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(-1,2)) (q:=(1,2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_457 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_673 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-4) (s-6,s-3) := by
  have id : lane96_263∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_263 := by simp [room96,lane96_263];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_263.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_263];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_263,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_674 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-4) (s-6,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_239.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_675 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-4) (s-5,s-1) := by
  have id : lane96_259∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_259 := by simp [room96,lane96_259];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_259.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_259];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_259,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_676 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-3) (s-7,s-2) := by
  have id : lane96_587∈topBook96.toList := by decide
  have room : room96 n (s-2,s-7) lane96_587 := by simp [room96,lane96_587];omega
  have pay : 2*((s-2,s-7):P45).2+lane96_587.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_587];omega
  have got := topWin96 (z:=(s-2,s-7)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_587,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_677 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-3) (s-7,s-1) := by
  have id : lane96_557∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_557 := by simp [room96,lane96_557];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_557.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_557];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_557,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_678 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-3) (s-5,s-1) := by
  have id : lane96_559∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_559 := by simp [room96,lane96_559];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_559.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_559];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_559,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_679 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-2) (s-7,s-1) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_211.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_680 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-2) (s-7,s) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-7) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-7):P45).2+lane96_115.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-7)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_681 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-1) (s-7,s) := by
  have id : lane96_129∈topBook96.toList := by decide
  have room : room96 n (s,s-7) lane96_129 := by simp [room96,lane96_129];omega
  have pay : 2*((s,s-7):P45).2+lane96_129.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_129];omega
  have got := topWin96 (z:=(s,s-7)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_129,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_682 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-4,s-1) (s-7,s+1) := by
  have id : lane96_127∈topBook96.toList := by decide
  have room : room96 n (s+1,s-7) lane96_127 := by simp [room96,lane96_127];omega
  have pay : 2*((s+1,s-7):P45).2+lane96_127.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_127];omega
  have got := topWin96 (z:=(s+1,s-7)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_127,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_682

end OMA.S_oeis_a225551.NearWestRecovery
