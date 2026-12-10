import SixthNewStock300
import SixthNewStock301
import SixthNewStock302
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_283 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-5,s+1) (s-3,s-8) (s-5,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s-2) (0,3)) (add45 (s-5,s-2) (2,-6)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(0,3)) (q:=(2,-6))
      (u:=(0,3)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_185 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_187 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_186 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_284 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-5,s+1) (s-3,s-8) (s-5,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s-1) (0,2)) (add45 (s-5,s-1) (2,-7)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(0,2)) (q:=(2,-7))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_188 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_285 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-5,s+1) (s-3,s-8) (s-4,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-2) (-1,3)) (add45 (s-4,s-2) (1,-6)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(-1,3)) (q:=(1,-6))
      (u:=(0,2)) (v:=(1,-6)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-6)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_190 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_191 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_189 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_286 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-5,s+1) (s-3,s) (s-5,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s-3) (0,4)) (add45 (s-5,s-3) (2,3)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(0,4)) (q:=(2,3))
      (u:=(0,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_182 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_184 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_183 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_287 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-5,s+1) (s-3,s) (s-5,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s-1) (0,2)) (add45 (s-5,s-1) (2,1)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(0,2)) (q:=(2,1))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_188 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_288 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-5,s+1) (s-3,s) (s-4,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-3) (-1,4)) (add45 (s-4,s-3) (1,3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(-1,4)) (q:=(1,3))
      (u:=(-1,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_181 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_180 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_179 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_289 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s-7) (s-4,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-2) (0,3)) (add45 (s-4,s-2) (2,-5)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(0,3)) (q:=(2,-5))
      (u:=(0,3)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-4)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_193 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_196 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_195 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_194 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_192 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_290 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s-7) (s-4,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (2,-6)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(2,-6))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_203 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_291 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s-7) (s-3,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-2) (-1,3)) (add45 (s-3,s-2) (1,-5)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(-1,3)) (q:=(1,-5))
      (u:=(0,2)) (v:=(1,-5)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-5)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_205 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_206 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_204 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_292 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s) (s-4,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-3) (0,4)) (add45 (s-4,s-3) (2,3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,4)) (q:=(2,3))
      (u:=(0,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_200 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_202 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_201 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_293 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s) (s-4,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (2,1)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(2,1))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_203 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_294 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-4,s+1) (s-2,s) (s-3,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-3) (-1,4)) (add45 (s-3,s-3) (1,3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(-1,4)) (q:=(1,3))
      (u:=(-1,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_199 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_198 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_197 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_295 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s-8) (s-5,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s-2) (2,3)) (add45 (s-5,s-2) (2,-6)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(2,3)) (q:=(2,-6))
      (u:=(2,3)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_210 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_212 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_211 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_296 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s-8) (s-5,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s-1) (2,2)) (add45 (s-5,s-1) (2,-7)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(2,2)) (q:=(2,-7))
      (u:=(2,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_213 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_214 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_297 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s-8) (s-5,s) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-5,s) (2,1)) (add45 (s-5,s) (2,-8)) (s-5,s) := by
    refine stepBridge102 (z:=(s-5,s)) (w:=(2,1)) (q:=(2,-8))
      (u:=(2,1)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_215 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_216 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_298 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s-8) (s-4,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-4,s-2) (1,3)) (add45 (s-4,s-2) (1,-6)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(1,3)) (q:=(1,-6))
      (u:=(1,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_209 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_208 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_207 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_299 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s) (s-5,s-3) := by
  have id : lane96_609∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_609 := by simp [room96,lane96_609];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_609.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_609];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_609,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_300 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s) (s-5,s-1) := by
  have id : lane96_255∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_255 := by simp [room96,lane96_255];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_255.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_255];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_255,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_301 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-3,s) (s-4,s-3) := by
  have id : lane96_611∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_611 := by simp [room96,lane96_611];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_611.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_611];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_611,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_302 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-1,s-6) (s-3,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-2) (0,3)) (add45 (s-3,s-2) (2,-4)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(0,3)) (q:=(2,-4))
      (u:=(0,3)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-4)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_218 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_221 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_220 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_219 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_217 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_303 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-1,s-6) (s-3,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (2,-5)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(2,-5))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_228 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_304 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-1,s-6) (s-2,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-2) (-1,3)) (add45 (s-2,s-2) (1,-4)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(-1,3)) (q:=(1,-4))
      (u:=(0,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_230 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_231 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_229 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_305 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-1,s) (s-3,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-3) (0,4)) (add45 (s-3,s-3) (2,3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(0,4)) (q:=(2,3))
      (u:=(0,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_225 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_227 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_226 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_306 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-3,s+1) (s-1,s) (s-3,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (2,1)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(2,1))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_228 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_306

end OMA.S_oeis_a225551.NearWestRecovery
