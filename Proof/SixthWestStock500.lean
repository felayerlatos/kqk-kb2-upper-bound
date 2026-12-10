import SixthWestStock600
import SixthWestStock601
import SixthWestStock602
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_167 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-10,s) (s-5,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-4) (3,2)) (add45 (s-5,s-4) (-5,4)) (s-5,s-4) := by
    refine stepBridge102 (z:=(s-5,s-4)) (w:=(3,2)) (q:=(-5,4))
      (u:=(3,2)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,2) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_36 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_33 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_32 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_168 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-10,s) (s-5,s-3) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-3) (3,1)) (add45 (s-5,s-3) (-5,3)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(3,1)) (q:=(-5,3))
      (u:=(3,1)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,1) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_33 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_37 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_35 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_34 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_169 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-10,s) (s-4,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-5) (2,3)) (add45 (s-4,s-5) (-6,5)) (s-4,s-5) := by
    refine stepBridge102 (z:=(s-4,s-5)) (w:=(2,3)) (q:=(-6,5))
      (u:=(2,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_17 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_16 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_13 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_170 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-10,s) (s-4,s-3) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-3) (2,1)) (add45 (s-4,s-3) (-6,3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(2,1)) (q:=(-6,3))
      (u:=(2,1)) (v:=(-2,-1)) (f₀:=(-1,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-2,-1)=[(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_14 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_171 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-10,s) (s-3,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-5) (1,3)) (add45 (s-3,s-5) (-7,5)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(1,3)) (q:=(-7,5))
      (u:=(1,3)) (v:=(-3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-3,1)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_19 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_15 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_16 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_18 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_172 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-10,s) (s-3,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-4) (1,2)) (add45 (s-3,s-4) (-7,4)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,2)) (q:=(-7,4))
      (u:=(1,2)) (v:=(-1,-2)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,-2)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_38 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_173 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-5,s-10) (s-4,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-6) (2,4)) (add45 (s-4,s-6) (-1,-4)) (s-4,s-6) := by
    refine stepBridge102 (z:=(s-4,s-6)) (w:=(2,4)) (q:=(-1,-4))
      (u:=(2,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_24 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_27 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_26 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_174 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-5,s-10) (s-4,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-4) (2,2)) (add45 (s-4,s-4) (-1,-6)) (s-4,s-4) := by
    refine stepBridge102 (z:=(s-4,s-4)) (w:=(2,2)) (q:=(-1,-6))
      (u:=(2,2)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_30 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_31 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_175 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-5,s-10) (s-3,s-6) := by
  have id : lane96_673∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_673 := by simp [room96,lane96_673];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_673.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_673];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_673,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_176 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-5,s-10) (s-3,s-5) := by
  have id : lane96_689∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_689 := by simp [room96,lane96_689];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_689.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_689];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_689,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_177 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-5,s-10) (s-3,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-4) (1,2)) (add45 (s-3,s-4) (-2,-6)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,2)) (q:=(-2,-6))
      (u:=(1,2)) (v:=(-2,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-2,0)=[(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_27 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_29 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_178 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-4,s-9) (s-5,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-4) (3,2)) (add45 (s-5,s-4) (1,-5)) (s-5,s-4) := by
    refine stepBridge102 (z:=(s-5,s-4)) (w:=(3,2)) (q:=(1,-5))
      (u:=(3,2)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,2) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_36 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_33 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_32 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_179 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-4,s-9) (s-5,s-3) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-3) (3,1)) (add45 (s-5,s-3) (1,-6)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(3,1)) (q:=(1,-6))
      (u:=(3,1)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,1) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_42 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_40 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_39 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_180 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-4,s-9) (s-5,s-2) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-2) (3,0)) (add45 (s-5,s-2) (1,-7)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(3,0)) (q:=(1,-7))
      (u:=(3,0)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,0) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_45 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_44 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_43 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_181 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-4,s-9) (s-3,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-4) (1,2)) (add45 (s-3,s-4) (-1,-5)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,2)) (q:=(-1,-5))
      (u:=(1,2)) (v:=(-1,-2)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,-2)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_38 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_182 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-2,s-7) (s-4,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-4) (2,2)) (add45 (s-4,s-4) (2,-3)) (s-4,s-4) := by
    refine stepBridge102 (z:=(s-4,s-4)) (w:=(2,2)) (q:=(2,-3))
      (u:=(2,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_55 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_56 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_183 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-2,s-7) (s-4,s-3) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-3) (2,1)) (add45 (s-4,s-3) (2,-4)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(2,1)) (q:=(2,-4))
      (u:=(2,1)) (v:=(0,-2)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (0,-2)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_41 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_42 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_184 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-2,s-7) (s-3,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-5) (1,3)) (add45 (s-3,s-5) (1,-2)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(1,3)) (q:=(1,-2))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_29 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_28 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_25 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_185 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s-1,s-6) (s-3,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-5) (1,3)) (add45 (s-3,s-5) (2,-1)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(1,3)) (q:=(2,-1))
      (u:=(1,3)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_9 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_7 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_8 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_10 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_186 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s,s-5) (s-3,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-4) (1,2)) (add45 (s-3,s-4) (3,-1)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,2)) (q:=(3,-1))
      (u:=(1,2)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-3,-1)=[(1,0),(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_12 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_11 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_187 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s-4) (s-4,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-6) (2,4)) (add45 (s-4,s-6) (5,2)) (s-4,s-6) := by
    refine stepBridge102 (z:=(s-4,s-6)) (w:=(2,4)) (q:=(5,2))
      (u:=(2,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_24 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_27 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_26 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_188 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s-4) (s-4,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-5) (2,3)) (add45 (s-4,s-5) (5,1)) (s-4,s-5) := by
    refine stepBridge102 (z:=(s-4,s-5)) (w:=(2,3)) (q:=(5,1))
      (u:=(2,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_17 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_16 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_13 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_189 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s-4) (s-4,s-3) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-3) (2,1)) (add45 (s-4,s-3) (5,-1)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(2,1)) (q:=(5,-1))
      (u:=(2,1)) (v:=(-2,-1)) (f₀:=(-1,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-2,-1)=[(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_14 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_190 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s-4) (s-3,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-6) (1,4)) (add45 (s-3,s-6) (4,2)) (s-3,s-6) := by
    refine stepBridge102 (z:=(s-3,s-6)) (w:=(1,4)) (q:=(4,2))
      (u:=(1,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_46 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_48 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_47 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_190

end OMA.S_oeis_a225551.NearWestRecovery
