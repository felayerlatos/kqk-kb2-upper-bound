import SixthWestStock300
import SixthWestStock301
import SixthWestStock302
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_450 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+5,s) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (1,3)) (add45 (s-2,s-3) (7,3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(1,3)) (q:=(7,3))
      (u:=(0,2)) (v:=(7,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (7,3)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_401 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_398 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_399 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_400 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_397 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_451 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+5,s) (s-2,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-2) (1,2)) (add45 (s-2,s-2) (7,2)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(1,2)) (q:=(7,2))
      (u:=(1,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-4)=[(-1,0),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_408 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_410 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_409 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_407 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_452 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+5,s) (s-1,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-3) (0,3)) (add45 (s-1,s-3) (6,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,3)) (q:=(6,3))
      (u:=(0,2)) (v:=(6,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (6,3)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_406 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_403 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_404 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_405 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_402 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_453 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+5,s) (s,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-3) (-1,3)) (add45 (s,s-3) (5,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,3)) (q:=(5,3))
      (u:=(-1,3)) (v:=(5,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (5,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_417 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_414 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_415 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_416 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_413 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_454 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+5,s) (s,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-2) (-1,2)) (add45 (s,s-2) (5,2)) (s,s-2) := by
    refine stepBridge102 (z:=(s,s-2)) (w:=(-1,2)) (q:=(5,2))
      (u:=(-1,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_412 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_411 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_455 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+5,s) (s+3,s-5) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+3,s-5) (-3,5)) (add45 (s+3,s-5) (2,5)) (s+3,s-5) := by
    refine stepBridge102 (z:=(s+3,s-5)) (w:=(-3,5)) (q:=(2,5))
      (u:=(-2,4)) (v:=(2,5)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,4) (2,5)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_435 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_428 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_432 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_430 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_436 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_434 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_429 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_427 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_456 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+5,s) (s+3,s-4) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+3,s-4) (-3,4)) (add45 (s+3,s-4) (2,4)) (s+3,s-4) := by
    refine stepBridge102 (z:=(s+3,s-4)) (w:=(-3,4)) (q:=(2,4))
      (u:=(-3,4)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,4) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_422 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_423 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_421 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_457 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+5,s) (s+3,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+3,s-3) (-3,3)) (add45 (s+3,s-3) (2,3)) (s+3,s-3) := by
    refine stepBridge102 (z:=(s+3,s-3)) (w:=(-3,3)) (q:=(2,3))
      (u:=(-3,3)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,3) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_425 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_426 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_424 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_458 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+5,s) (s+4,s-5) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+4,s-5) (-4,5)) (add45 (s+4,s-5) (1,5)) (s+4,s-5) := by
    refine stepBridge102 (z:=(s+4,s-5)) (w:=(-4,5)) (q:=(1,5))
      (u:=(-3,4)) (v:=(1,5)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,4) (1,5)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_431 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_436 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_434 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_432 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_430 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_459 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+5,s) (s+4,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+4,s-3) (-4,3)) (add45 (s+4,s-3) (1,3)) (s+4,s-3) := by
    refine stepBridge102 (z:=(s+4,s-3)) (w:=(-4,3)) (q:=(1,3))
      (u:=(-3,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,2) (1,3)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_433 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_437 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_436 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_432 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_460 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s) (s+5,s) (s+3,s-6) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+3,s-6) (-2,6)) (add45 (s+3,s-6) (2,6)) (s+3,s-6) := by
    refine stepBridge102 (z:=(s+3,s-6)) (w:=(-2,6)) (q:=(2,6))
      (u:=(-2,6)) (v:=(2,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,6) (2,-2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_444 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_439 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_442 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_441 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_445 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_438 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_461 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s) (s+5,s) (s+3,s-5) := by
  have id : lane104_356∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_356 := by simp [room96,lane104_356];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_356.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_356];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_356,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_462 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s) (s+5,s) (s+3,s-4) := by
  have id : lane104_724∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_724 := by simp [room96,lane104_724];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_724.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_724];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_724,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_463 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s) (s+5,s) (s+4,s-6) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+4,s-6) (-3,6)) (add45 (s+4,s-6) (1,6)) (s+4,s-6) := by
    refine stepBridge102 (z:=(s+4,s-6)) (w:=(-3,6)) (q:=(1,6))
      (u:=(-3,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_445 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_442 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_441 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_464 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s) (s+5,s) (s+4,s-4) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+4,s-4) (-3,4)) (add45 (s+4,s-4) (1,4)) (s+4,s-4) := by
    refine stepBridge102 (z:=(s+4,s-4)) (w:=(-3,4)) (q:=(1,4))
      (u:=(-3,4)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,4) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_449 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_448 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_447 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_465 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s+1) (s+5,s-8) (s+3,s-7) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+3,s-7) (-2,8)) (add45 (s+3,s-7) (2,-1)) (s+3,s-7) := by
    refine stepBridge102 (z:=(s+3,s-7)) (w:=(-2,8)) (q:=(2,-1))
      (u:=(-3,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_418 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_420 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_419 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_466 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s+1) (s+5,s-8) (s+3,s-5) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+3,s-5) (-2,6)) (add45 (s+3,s-5) (2,-3)) (s+3,s-5) := by
    refine stepBridge102 (z:=(s+3,s-5)) (w:=(-2,6)) (q:=(2,-3))
      (u:=(-2,5)) (v:=(2,-3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,5) (2,-3)=[(1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_445 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_443 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_446 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_444 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_440 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_439 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_467 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s+1) (s+5,s-8) (s+4,s-5) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+4,s-5) (-3,6)) (add45 (s+4,s-5) (1,-3)) (s+4,s-5) := by
    refine stepBridge102 (z:=(s+4,s-5)) (w:=(-3,6)) (q:=(1,-3))
      (u:=(-3,5)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,5) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_442 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_446 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_444 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_443 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_468 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s+1) (s+5,s-1) (s+3,s-4) := by
  have id : lane104_2∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_2 := by simp [room96,lane104_2];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_2.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_2];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_2,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_469 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s+1) (s+5,s-1) (s+3,s-2) := by
  have id : lane104_102∈topBook104.toList := by decide
  have room : room96 n (s+3,s-2) lane104_102 := by simp [room96,lane104_102];omega
  have pay : 2*((s+3,s-2):P45).2+lane104_102.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_102];omega
  have got := topWin104 (z:=(s+3,s-2)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_102,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_470 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s+1) (s+5,s-1) (s+4,s-4) := by
  have id : lane104_166∈topBook104.toList := by decide
  have room : room96 n (s+4,s-4) lane104_166 := by simp [room96,lane104_166];omega
  have pay : 2*((s+4,s-4):P45).2+lane104_166.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_166];omega
  have got := topWin104 (z:=(s+4,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_166,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_471 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+2,s) (s+5,s) (s+3,s-3) := by
  have id : lane104_520∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_520 := by simp [room96,lane104_520];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_520.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_520];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_520,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_472 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+2,s) (s+5,s) (s+4,s-3) := by
  have id : lane104_522∈topBook104.toList := by decide
  have room : room96 n (s+4,s-3) lane104_522 := by simp [room96,lane104_522];omega
  have pay : 2*((s+4,s-3):P45).2+lane104_522.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_522];omega
  have got := topWin104 (z:=(s+4,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_522,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_472

end OMA.S_oeis_a225551.NearWestRecovery
