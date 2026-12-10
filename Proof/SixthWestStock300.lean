import SixthWestStock400
import SixthWestStock401
import SixthWestStock402
import SixthWestStock403
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_397 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s+5,s) (s-3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-4) (1,3)) (add45 (s-3,s-4) (8,4)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,3)) (q:=(8,4))
      (u:=(1,2)) (v:=(8,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (8,4)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_295 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_290 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_292 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_294 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_291 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_289 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_398 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s+5,s) (s-3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-3) (1,2)) (add45 (s-3,s-3) (8,3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(1,2)) (q:=(8,3))
      (u:=(1,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-4)=[(-1,0),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_299 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_301 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_300 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_298 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_399 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s+5,s) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (0,3)) (add45 (s-2,s-4) (7,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(0,3)) (q:=(7,4))
      (u:=(0,2)) (v:=(7,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (7,4)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_297 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_293 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_294 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_296 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_292 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_400 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s+5,s) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (-1,3)) (add45 (s-1,s-4) (6,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(-1,3)) (q:=(6,4))
      (u:=(-1,3)) (v:=(6,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (6,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_312 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_309 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_310 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_311 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_308 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_401 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s+5,s) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (-1,2)) (add45 (s-1,s-3) (6,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(-1,2)) (q:=(6,3))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_307 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_402 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+5,s) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (7,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(7,4))
      (u:=(0,2)) (v:=(7,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (7,4)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_297 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_293 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_294 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_296 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_292 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_403 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+5,s) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (1,2)) (add45 (s-2,s-3) (7,3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(1,2)) (q:=(7,3))
      (u:=(1,2)) (v:=(4,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (4,0)=[(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_320 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_321 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_319 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_318 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_404 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+5,s) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (0,3)) (add45 (s-1,s-4) (6,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,3)) (q:=(6,4))
      (u:=(0,3)) (v:=(6,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (6,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_327 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_324 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_325 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_326 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_323 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_405 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+5,s) (s,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-4) (-1,3)) (add45 (s,s-4) (5,4)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(-1,3)) (q:=(5,4))
      (u:=(0,2)) (v:=(5,4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (5,4)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_335 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_336 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_334 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_406 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+5,s) (s,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-3) (-1,2)) (add45 (s,s-3) (5,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,2)) (q:=(5,3))
      (u:=(-1,2)) (v:=(2,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (2,0)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_322 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_321 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_407 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s-1,s-6) (s-3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-3) (2,3)) (add45 (s-3,s-3) (2,-3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(2,3)) (q:=(2,-3))
      (u:=(1,2)) (v:=(2,-3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-3)=[(1,0),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_306 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_305 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_303 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_302 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_408 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s-1,s-6) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (2,2)) (add45 (s-3,s-2) (2,-4)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(2,2)) (q:=(2,-4))
      (u:=(2,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_328 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_329 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_409 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s-1,s-6) (s-3,s-1) := by
  have id : lane96_523∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_523 := by simp [room96,lane96_523];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_523.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_523];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_410 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s-1,s-6) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (1,3)) (add45 (s-2,s-3) (1,-3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(1,3)) (q:=(1,-3))
      (u:=(0,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-3)=[(-1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_304 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_305 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_411 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+1,s) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (0,3)) (add45 (s-1,s-3) (2,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,3)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_317 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_314 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_316 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_313 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_412 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+1,s) (s,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-3) (-1,3)) (add45 (s,s-3) (1,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,3)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_315 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_316 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_314 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_413 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+5,s-2) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (0,4)) (add45 (s-1,s-4) (6,2)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,4)) (q:=(6,2))
      (u:=(1,3)) (v:=(6,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (6,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_348 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_342 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_346 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_344 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_349 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_347 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_343 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_341 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_414 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+5,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (0,3)) (add45 (s-1,s-3) (6,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,3)) (q:=(6,1))
      (u:=(1,2)) (v:=(6,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (6,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_349 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_343 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_345 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_348 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_342 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_415 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+5,s-2) (s,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-4) (-1,4)) (add45 (s,s-4) (5,2)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(-1,4)) (q:=(5,2))
      (u:=(0,3)) (v:=(5,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (5,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_351 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_345 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_349 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_347 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_352 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_350 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_346 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_344 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_416 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+5,s-2) (s+1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-4) (-2,4)) (add45 (s+1,s-4) (4,2)) (s+1,s-4) := by
    refine stepBridge102 (z:=(s+1,s-4)) (w:=(-2,4)) (q:=(4,2))
      (u:=(-2,4)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,4) (3,1)=[(1,0),(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_333 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_331 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_332 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_330 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_417 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+5,s-2) (s+1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-3) (-2,3)) (add45 (s+1,s-3) (4,1)) (s+1,s-3) := by
    refine stepBridge102 (z:=(s+1,s-3)) (w:=(-2,3)) (q:=(4,1))
      (u:=(-1,2)) (v:=(4,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (4,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_354 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_349 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_351 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_353 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_348 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_418 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-8) (s+2,s-7) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-7) (-2,7)) (add45 (s+2,s-7) (3,-1)) (s+2,s-7) := by
    refine stepBridge102 (z:=(s+2,s-7)) (w:=(-2,7)) (q:=(3,-1))
      (u:=(-2,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_340 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_337 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_339 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_338 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_419 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-8) (s+2,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-6) (-2,6)) (add45 (s+2,s-6) (3,-2)) (s+2,s-6) := by
    refine stepBridge102 (z:=(s+2,s-6)) (w:=(-2,6)) (q:=(3,-2))
      (u:=(-2,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_361 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_358 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_360 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_359 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_420 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-8) (s+4,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-6) (-4,6)) (add45 (s+4,s-6) (1,-2)) (s+4,s-6) := by
    refine stepBridge102 (z:=(s+4,s-6)) (w:=(-4,6)) (q:=(1,-2))
      (u:=(-3,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_370 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_368 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_367 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_420

end OMA.S_oeis_a225551.NearWestRecovery
