import SixthWestStock402
import SixthWestStock403
import SixthWestStock404
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_421 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-3) (s+2,s-5) := by
  have id : lane104_950∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_950 := by simp [room96,lane104_950];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_950.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_950];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_950,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_422 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-3) (s+2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-4) (-2,4)) (add45 (s+2,s-4) (3,1)) (s+2,s-4) := by
    refine stepBridge102 (z:=(s+2,s-4)) (w:=(-2,4)) (q:=(3,1))
      (u:=(-2,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_357 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_356 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_355 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_423 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-3) (s+4,s-5) := by
  have id : lane104_0∈topBook104.toList := by decide
  have room : room96 n (s+4,s-5) lane104_0 := by simp [room96,lane104_0];omega
  have pay : 2*((s+4,s-5):P45).2+lane104_0.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_0];omega
  have got := topWin104 (z:=(s+4,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_0,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_424 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-2) (s+2,s-4) := by
  have id : lane104_160∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_160 := by simp [room96,lane104_160];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_160.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_160];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_160,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_425 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-2) (s+2,s-3) := by
  have id : lane104_326∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_326 := by simp [room96,lane104_326];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_326.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_326];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_326,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_426 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-2) (s+4,s-4) := by
  have id : lane96_270∈topBook96.toList := by decide
  have room : room96 n (s+4,s-4) lane96_270 := by simp [room96,lane96_270];omega
  have pay : 2*((s+4,s-4):P45).2+lane96_270.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_270];omega
  have got := topWin96 (z:=(s+4,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_270,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_427 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+2,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-6) (-1,5)) (add45 (s+2,s-6) (3,6)) (s+2,s-6) := by
    refine stepBridge102 (z:=(s+2,s-6)) (w:=(-1,5)) (q:=(3,6))
      (u:=(-1,5)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,5) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_362 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_364 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_363 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_428 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+2,s-5) := by
  have id : lane96_716∈topBook96.toList := by decide
  have room : room96 n (s+2,s-5) lane96_716 := by simp [room96,lane96_716];omega
  have pay : 2*((s+2,s-5):P45).2+lane96_716.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_716];omega
  have got := topWin96 (z:=(s+2,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_716,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_429 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+2,s-4) := by
  have id : lane96_746∈topBook96.toList := by decide
  have room : room96 n (s+2,s-4) lane96_746 := by simp [room96,lane96_746];omega
  have pay : 2*((s+2,s-4):P45).2+lane96_746.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_746];omega
  have got := topWin96 (z:=(s+2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_746,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_430 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+3,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-6) (-2,5)) (add45 (s+3,s-6) (2,6)) (s+3,s-6) := by
    refine stepBridge102 (z:=(s+3,s-6)) (w:=(-2,5)) (q:=(2,6))
      (u:=(-2,5)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,5) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_372 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_373 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_371 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_431 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+3,s-5) := by
  have id : lane96_718∈topBook96.toList := by decide
  have room : room96 n (s+3,s-5) lane96_718 := by simp [room96,lane96_718];omega
  have pay : 2*((s+3,s-5):P45).2+lane96_718.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_718];omega
  have got := topWin96 (z:=(s+3,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_718,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_432 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+3,s-4) := by
  have id : lane96_616∈topBook96.toList := by decide
  have room : room96 n (s+3,s-4) lane96_616 := by simp [room96,lane96_616];omega
  have pay : 2*((s+3,s-4):P45).2+lane96_616.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_616];omega
  have got := topWin96 (z:=(s+3,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_616,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_433 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+3,s-3) := by
  have id : lane96_504∈topBook96.toList := by decide
  have room : room96 n (s+3,s-3) lane96_504 := by simp [room96,lane96_504];omega
  have pay : 2*((s+3,s-3):P45).2+lane96_504.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_504];omega
  have got := topWin96 (z:=(s+3,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_504,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_434 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+4,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-6) (-3,5)) (add45 (s+4,s-6) (1,6)) (s+4,s-6) := by
    refine stepBridge102 (z:=(s+4,s-6)) (w:=(-3,5)) (q:=(1,6))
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

theorem sixthWestStockStep_435 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+4,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-5) (-3,4)) (add45 (s+4,s-5) (1,5)) (s+4,s-5) := by
    refine stepBridge102 (z:=(s+4,s-5)) (w:=(-3,4)) (q:=(1,5))
      (u:=(-3,4)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,4) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_376 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_375 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_374 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_436 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+4,s-4) := by
  have id : lane96_506∈topBook96.toList := by decide
  have room : room96 n (s+4,s-4) lane96_506 := by simp [room96,lane96_506];omega
  have pay : 2*((s+4,s-4):P45).2+lane96_506.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_506];omega
  have got := topWin96 (z:=(s+4,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_506,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_437 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s-1) (s+5,s) (s+4,s-2) := by
  have id : lane96_242∈topBook96.toList := by decide
  have room : room96 n (s+4,s-2) lane96_242 := by simp [room96,lane96_242];omega
  have pay : 2*((s+4,s-2):P45).2+lane96_242.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_242];omega
  have got := topWin96 (z:=(s+4,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_242,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_438 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+2,s-7) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-7) (-1,7)) (add45 (s+2,s-7) (3,-1)) (s+2,s-7) := by
    refine stepBridge102 (z:=(s+2,s-7)) (w:=(-1,7)) (q:=(3,-1))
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

theorem sixthWestStockStep_439 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+2,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-6) (-1,6)) (add45 (s+2,s-6) (3,-2)) (s+2,s-6) := by
    refine stepBridge102 (z:=(s+2,s-6)) (w:=(-1,6)) (q:=(3,-2))
      (u:=(-1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_383 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_380 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_382 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_381 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_440 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-4) (-1,4)) (add45 (s+2,s-4) (3,-4)) (s+2,s-4) := by
    refine stepBridge102 (z:=(s+2,s-4)) (w:=(-1,4)) (q:=(3,-4))
      (u:=(-1,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_379 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_378 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_377 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_441 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+3,s-7) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-7) (-2,7)) (add45 (s+3,s-7) (2,-1)) (s+3,s-7) := by
    refine stepBridge102 (z:=(s+3,s-7)) (w:=(-2,7)) (q:=(2,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_365 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_369 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_366 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_442 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+3,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-5) (-2,5)) (add45 (s+3,s-5) (2,-3)) (s+3,s-5) := by
    refine stepBridge102 (z:=(s+3,s-5)) (w:=(-2,5)) (q:=(2,-3))
      (u:=(-2,5)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,5) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_385 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_386 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_384 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_443 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-4) (-2,4)) (add45 (s+3,s-4) (2,-4)) (s+3,s-4) := by
    refine stepBridge102 (z:=(s+3,s-4)) (w:=(-2,4)) (q:=(2,-4))
      (u:=(-2,4)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,4) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_388 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_389 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_387 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_444 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+4,s-6) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-6) (-3,6)) (add45 (s+4,s-6) (1,-2)) (s+4,s-6) := by
    refine stepBridge102 (z:=(s+4,s-6)) (w:=(-3,6)) (q:=(1,-2))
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

#print axioms sixthWestStockStep_444

end OMA.S_oeis_a225551.NearWestRecovery
