import SixthWestStock504
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_337 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-8) (s+1,s-7) := by
  have id : lane104_44∈topBook104.toList := by decide
  have room : room96 n (s+1,s-7) lane104_44 := by simp [room96,lane104_44];omega
  have pay : 2*((s+1,s-7):P45).2+lane104_44.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_44];omega
  have got := topWin104 (z:=(s+1,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_44,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_338 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-8) (s+1,s-6) := by
  have id : lane104_298∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_298 := by simp [room96,lane104_298];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_298.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_298];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_298,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_339 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-8) (s+2,s-6) := by
  have id : lane104_368∈topBook104.toList := by decide
  have room : room96 n (s+2,s-6) lane104_368 := by simp [room96,lane104_368];omega
  have pay : 2*((s+2,s-6):P45).2+lane104_368.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_368];omega
  have got := topWin104 (z:=(s+2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_368,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_340 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-8) (s+3,s-7) := by
  have id : lane104_686∈topBook104.toList := by decide
  have room : room96 n (s+3,s-7) lane104_686 := by simp [room96,lane104_686];omega
  have pay : 2*((s+3,s-7):P45).2+lane104_686.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_686];omega
  have got := topWin104 (z:=(s+3,s-7)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_686,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_341 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s-2,s-5) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-5) (2,4)) (add45 (s-2,s-5) (7,3)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(2,4)) (q:=(7,3))
      (u:=(2,4)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_269 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_267 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_266 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_268 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_342 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s-2,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-4) (2,3)) (add45 (s-2,s-4) (7,2)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(2,3)) (q:=(7,2))
      (u:=(2,3)) (v:=(6,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (6,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_279 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_276 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_277 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_278 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_275 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_343 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s-2,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-3) (2,2)) (add45 (s-2,s-3) (7,1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,2)) (q:=(7,1))
      (u:=(2,2)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_265 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_264 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_263 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_344 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s-1,s-5) := by
  have id : lane104_955∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_955 := by simp [room96,lane104_955];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_955.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_955];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_955,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_345 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s-1,s-4) := by
  have id : lane104_957∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_957 := by simp [room96,lane104_957];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_957.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_957];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_957,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_346 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-1,s-3) (1,2)) (add45 (s-1,s-3) (6,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,2)) (q:=(6,1))
      (u:=(1,2)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_271 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_270 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_267 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_347 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s,s-5) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-5) (0,4)) (add45 (s,s-5) (5,3)) (s,s-5) := by
    refine stepBridge102 (z:=(s,s-5)) (w:=(0,4)) (q:=(5,3))
      (u:=(0,4)) (v:=(5,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (5,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_284 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_281 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_282 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_283 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_280 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_348 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s,s-4) := by
  have id : lane104_926∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_926 := by simp [room96,lane104_926];omega
  have pay : 2*((s,s-4):P45).2+lane104_926.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_926];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_926,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_349 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-3) (0,2)) (add45 (s,s-3) (5,1)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(0,2)) (q:=(5,1))
      (u:=(0,2)) (v:=(0,1)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (0,1)=[(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_273 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_272 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_350 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s+1,s-5) := by
  have id : lane104_176∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_176 := by simp [room96,lane104_176];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_176.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_176];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_176,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_351 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s+1,s-4) := by
  have id : lane104_178∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_178 := by simp [room96,lane104_178];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_178.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_178];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_178,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_352 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s+1,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s+1,s-3) (-1,2)) (add45 (s+1,s-3) (4,1)) (s+1,s-3) := by
    refine stepBridge102 (z:=(s+1,s-3)) (w:=(-1,2)) (q:=(4,1))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_274 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_353 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s+2,s-4) := by
  have id : lane104_1074∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_1074 := by simp [room96,lane104_1074];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_1074.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_1074];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1074,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_354 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+5,s-2) (s+2,s-3) := by
  have id : lane104_1076∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_1076 := by simp [room96,lane104_1076];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_1076.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_1076];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1076,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_355 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s,s-3) (s+1,s-5) := by
  have id : lane104_96∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_96 := by simp [room96,lane104_96];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_96.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_96];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_96,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_356 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s,s-3) (s+3,s-5) := by
  have id : lane104_98∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_98 := by simp [room96,lane104_98];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_98.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_98];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_98,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_357 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s,s-3) (s+3,s-4) := by
  have id : lane104_310∈topBook104.toList := by decide
  have room : room96 n (s+3,s-4) lane104_310 := by simp [room96,lane104_310];omega
  have pay : 2*((s+3,s-4):P45).2+lane104_310.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_310];omega
  have got := topWin104 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_310,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_358 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+5,s-7) (s+1,s-6) := by
  have id : lane104_44∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_44 := by simp [room96,lane104_44];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_44.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_44];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_44,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_359 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+5,s-7) (s+1,s-5) := by
  have id : lane104_298∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_298 := by simp [room96,lane104_298];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_298.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_298];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_298,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_360 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s) (s+5,s-7) (s+2,s-5) := by
  have id : lane104_368∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_368 := by simp [room96,lane104_368];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_368.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_368];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_368,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_360

end OMA.S_oeis_a225551.NearWestRecovery
