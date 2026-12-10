import SixthNewStock400
import SixthNewStock401
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_179 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-5) (s-5,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-4) (0,5)) (add45 (s-5,s-4) (2,-1)) (s-5,s-4) := by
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
      convert sixthNewStockStep_54 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_58 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_55 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_180 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-5) (s-5,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-2) (0,3)) (add45 (s-5,s-2) (2,-3)) (s-5,s-2) := by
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
      convert sixthNewStockStep_53 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_51 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_50 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_181 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-5) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (-1,3)) (add45 (s-4,s-2) (1,-3)) (s-4,s-2) := by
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
      convert sixthNewStockStep_57 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_58 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_182 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-4) (s-6,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-6,s-3) (1,4)) (add45 (s-6,s-3) (3,-1)) (s-6,s-3) := by
    refine stepBridge102 (z:=(s-6,s-3)) (w:=(1,4)) (q:=(3,-1))
      (u:=(1,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_48 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_52 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_49 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_183 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-4) (s-6,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-6,s-2) (1,3)) (add45 (s-6,s-2) (3,-2)) (s-6,s-2) := by
    refine stepBridge102 (z:=(s-6,s-2)) (w:=(1,3)) (q:=(3,-2))
      (u:=(1,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_47 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_46 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_45 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_184 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-4) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (-1,3)) (add45 (s-4,s-2) (1,-2)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(-1,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_44 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_185 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-3) (s-6,s-2) := by
  have id : lane96_603∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_603 := by simp [room96,lane96_603];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_603.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_603];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_603,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_186 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-3) (s-6,s-1) := by
  have id : lane96_589∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_589 := by simp [room96,lane96_589];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_589.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_589];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_589,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_187 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-3) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (-1,2)) (add45 (s-4,s-1) (1,-2)) (s-4,s-1) := by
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
      convert sixthNewStockStep_78 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_188 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-5,s+1) (s-3,s-2) (s-6,s-1) := by
  have id : lane96_237∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_237 := by simp [room96,lane96_237];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_237.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_237];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_189 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-3,s-8) (s-5,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-3) (1,3)) (add45 (s-5,s-3) (2,-5)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(1,3)) (q:=(2,-5))
      (u:=(1,3)) (v:=(2,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (2,-2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_58 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_55 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_57 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_56 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_59 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_54 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_190 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-3,s-8) (s-5,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-2) (1,2)) (add45 (s-5,s-2) (2,-6)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(1,2)) (q:=(2,-6))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_60 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_61 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_191 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s) (s-3,s-8) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (0,3)) (add45 (s-4,s-3) (1,-5)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,3)) (q:=(1,-5))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_59 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_57 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_56 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_192 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-3,s-6) (s-5,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-3) (1,4)) (add45 (s-5,s-3) (2,-3)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(1,4)) (q:=(2,-3))
      (u:=(1,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_67 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_64 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_63 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_193 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-3,s-6) (s-5,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-2) (1,3)) (add45 (s-5,s-2) (2,-4)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(1,3)) (q:=(2,-4))
      (u:=(1,3)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_64 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_68 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_66 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_65 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_194 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-3,s-6) (s-5,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-1) (1,2)) (add45 (s-5,s-1) (2,-5)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(1,2)) (q:=(2,-5))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_79 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_80 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_195 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-3,s-6) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (0,4)) (add45 (s-4,s-3) (1,-3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,4)) (q:=(1,-3))
      (u:=(1,3)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_81 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_84 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_83 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_82 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_196 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-3,s-6) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (1,-5)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(1,-5))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_78 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_197 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-5) (s-4,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-4) (0,5)) (add45 (s-4,s-4) (2,-1)) (s-4,s-4) := by
    refine stepBridge102 (z:=(s-4,s-4)) (w:=(0,5)) (q:=(2,-1))
      (u:=(1,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_85 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_89 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_86 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_198 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-5) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (0,3)) (add45 (s-4,s-2) (2,-3)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(0,3)) (q:=(2,-3))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_77 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_75 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_74 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_199 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-5) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (-1,3)) (add45 (s-3,s-2) (1,-3)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(-1,3)) (q:=(1,-3))
      (u:=(0,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-3)=[(-1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_88 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_89 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_200 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-4) (s-5,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-3) (1,4)) (add45 (s-5,s-3) (3,-1)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(1,4)) (q:=(3,-1))
      (u:=(1,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_72 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_76 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_73 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_201 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-4) (s-5,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-5,s-2) (1,3)) (add45 (s-5,s-2) (3,-2)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(1,3)) (q:=(3,-2))
      (u:=(1,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_71 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_70 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_69 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_202 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-4,s+1) (s-2,s-4) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (-1,3)) (add45 (s-3,s-2) (1,-2)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(-1,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_62 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_202

end OMA.S_oeis_a225551.NearWestRecovery
