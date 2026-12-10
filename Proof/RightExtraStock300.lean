import RightExtraStock400
import RightExtraStock401
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_229 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-6) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (0,3)) (add45 (s-4,s-2) (2,-4)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(0,3)) (q:=(2,-4))
      (u:=(0,3)) (v:=(1,-5)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-5)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_188 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_191 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_190 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_189 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_187 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_230 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-6) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (2,-5)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(2,-5))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_197 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_231 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-6) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (-1,3)) (add45 (s-3,s-2) (1,-4)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(-1,3)) (q:=(1,-4))
      (u:=(-1,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_185 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_186 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_184 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_232 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-4) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (0,4)) (add45 (s-4,s-3) (2,-1)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,4)) (q:=(2,-1))
      (u:=(0,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_194 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_193 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_192 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_233 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-4) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (2,-3)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(2,-3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_195 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_234 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-4) (s-3,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-1) (-1,2)) (add45 (s-3,s-1) (1,-3)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(-1,2)) (q:=(1,-3))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_196 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_235 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s) (s-1,s-5) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (0,2)) (add45 (s-3,s-2) (2,-3)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(0,2)) (q:=(2,-3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_202 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_236 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s) (s-1,s-5) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (-1,3)) (add45 (s-2,s-3) (1,-2)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(-1,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_198 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_237 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s+2) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (0,3)) (add45 (s-3,s-2) (2,4)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(0,3)) (q:=(2,4))
      (u:=(0,3)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,4)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_204 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_207 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_206 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_205 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_203 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_238 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s+2) (s-3,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (2,3)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_211 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_239 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+1) (s-1,s+2) (s-2,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-2) (-1,3)) (add45 (s-2,s-2) (1,4)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(-1,3)) (q:=(1,4))
      (u:=(-1,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_210 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_209 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_208 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_240 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+2) (s-1,s-5) (s-3,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-1) (0,3)) (add45 (s-3,s-1) (2,-4)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,3)) (q:=(2,-4))
      (u:=(0,3)) (v:=(1,-5)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-5)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_213 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_216 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_215 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_214 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_212 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_241 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+2) (s-1,s-5) (s-3,s) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s) (0,2)) (add45 (s-3,s) (2,-5)) (s-3,s) := by
    refine stepBridge102 (z:=(s-3,s)) (w:=(0,2)) (q:=(2,-5))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_220 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_242 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-3,s+2) (s-1,s-5) (s-2,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-1) (-1,3)) (add45 (s-2,s-1) (1,-4)) (s-2,s-1) := by
    refine stepBridge102 (z:=(s-2,s-1)) (w:=(-1,3)) (q:=(1,-4))
      (u:=(-1,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_219 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_218 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_217 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_243 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s+1,s) (s-3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-3) (1,3)) (add45 (s-3,s-3) (4,3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(1,3)) (q:=(4,3))
      (u:=(0,2)) (v:=(4,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (4,3)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_200 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_201 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_199 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_244 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s+1,s) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (1,2)) (add45 (s-3,s-2) (4,2)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(1,2)) (q:=(4,2))
      (u:=(1,2)) (v:=(0,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (0,-2)=[(1,0),(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_223 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_221 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_222 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_245 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s+1,s) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (-1,3)) (add45 (s-1,s-3) (2,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(-1,3)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_228 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_225 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_227 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_224 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_246 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s) (s+1,s) (s,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-3) (-2,3)) (add45 (s,s-3) (1,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-2,3)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_226 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_227 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_225 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_246

end OMA.S_oeis_a225551.NearWestRecovery
