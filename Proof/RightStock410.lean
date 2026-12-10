import RightStock507
import RightStock508
import RightStock509
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_529 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s) (s,s-4) (s-2,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-3) (0,3)) (add45 (s-2,s-3) (2,-1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(0,3)) (q:=(2,-1))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_228 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_530 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-2,s+1) (s-1,s-3) (s-3,s-2) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_243.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_531 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+1,s) (s-2,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (3,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(3,4))
      (u:=(0,2)) (v:=(3,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (3,4)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_227 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_225 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_226 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_224 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_532 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+1,s) (s-1,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-1,s-4) (0,3)) (add45 (s-1,s-4) (2,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,3)) (q:=(2,4))
      (u:=(0,3)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_257 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_259 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_256 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_533 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+1,s) (s-1,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-1,s-3) (0,2)) (add45 (s-1,s-3) (2,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,2)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,0)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_258 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_257 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_534 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+1,s) (s,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-4) (-1,3)) (add45 (s,s-4) (1,4)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(-1,3)) (q:=(1,4))
      (u:=(-1,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_239 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_240 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_238 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_535 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+1,s) (s,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-3) (-1,2)) (add45 (s,s-3) (1,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,2)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_255 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_536 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+2,s) (s,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-4) (-1,3)) (add45 (s,s-4) (2,4)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(-1,3)) (q:=(2,4))
      (u:=(-1,3)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_263 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_264 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_262 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_537 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+2,s) (s,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-3) (-1,2)) (add45 (s,s-3) (2,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,2)) (q:=(2,3))
      (u:=(-1,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_261 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_260 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_538 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+2,s) (s+1,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s+1,s-4) (-2,3)) (add45 (s+1,s-4) (1,4)) (s+1,s-4) := by
    refine stepBridge102 (z:=(s+1,s-4)) (w:=(-2,3)) (q:=(1,4))
      (u:=(-1,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_268 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_269 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_267 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_539 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+2,s) (s+1,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s+1,s-3) (-2,2)) (add45 (s+1,s-3) (1,3)) (s+1,s-3) := by
    refine stepBridge102 (z:=(s+1,s-3)) (w:=(-2,2)) (q:=(1,3))
      (u:=(-2,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,2) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_266 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_265 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_540 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+2,s) (s+1,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s+1,s-2) (-2,1)) (add45 (s+1,s-2) (1,2)) (s+1,s-2) := by
    refine stepBridge102 (z:=(s+1,s-2)) (w:=(-2,1)) (q:=(1,2))
      (u:=(-2,0)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,0) (1,2)=[(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_247 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_541 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-4,s-2) (s-3,s-5) := by
  have id : lane104_437∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_437 := by simp [room96,lane104_437];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_437.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_437];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_437,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_542 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-4,s-2) (s-2,s-5) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-5) (1,5)) (add45 (s-2,s-5) (-2,3)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(1,5)) (q:=(-2,3))
      (u:=(1,4)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-2,3)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_250 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_252 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_254 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_253 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_251 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_249 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_543 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-4,s-2) (s-2,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-3) (1,3)) (add45 (s-2,s-3) (-2,1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(1,3)) (q:=(-2,1))
      (u:=(2,2)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_272 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_271 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_270 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_544 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-3,s-2) (s-2,s-5) := by
  have id : lane104_913∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_913 := by simp [room96,lane104_913];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_913.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_913];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_913,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_545 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-3,s-2) (s-1,s-5) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-1,s-5) (0,5)) (add45 (s-1,s-5) (-2,3)) (s-1,s-5) := by
    refine stepBridge102 (z:=(s-1,s-5)) (w:=(0,5)) (q:=(-2,3))
      (u:=(1,4)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-2,3)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_274 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_276 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_278 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_277 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_275 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_273 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_546 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-3,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-1,s-3) (0,3)) (add45 (s-1,s-3) (-2,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,3)) (q:=(-2,1))
      (u:=(1,2)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_279 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_278 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_275 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_547 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-6) (s-4,s-3) := by
  have id : lane96_785∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_785 := by simp [room96,lane96_785];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_785.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_785];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_785,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_548 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-6) (s-4,s-2) := by
  have id : lane96_781∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_781 := by simp [room96,lane96_781];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_781.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_781];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_781,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_549 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-6) (s-3,s-4) := by
  have id : lane96_787∈topBook96.toList := by decide
  have room : room96 n (s-4,s-3) lane96_787 := by simp [room96,lane96_787];omega
  have pay : 2*((s-4,s-3):P45).2+lane96_787.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_787];omega
  have got := topWin96 (z:=(s-4,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_787,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_550 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-6) (s-3,s-2) := by
  have id : lane96_783∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_783 := by simp [room96,lane96_783];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_783.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_783];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_783,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_551 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s+1,s-3) (s-2,s-5) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-5) (1,5)) (add45 (s-2,s-5) (3,2)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(1,5)) (q:=(3,2))
      (u:=(2,4)) (v:=(3,2)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (3,2)=[(-1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_281 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_284 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_286 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_285 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_282 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_280 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_552 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s+1,s-3) (s-2,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-4) (1,4)) (add45 (s-2,s-4) (3,1)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,4)) (q:=(3,1))
      (u:=(2,3)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (3,1)=[(1,0),(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_286 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_282 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_283 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_281 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_552

end OMA.S_oeis_a225551.NearWestRecovery
