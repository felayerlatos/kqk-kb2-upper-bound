import RightExtraStock500
import RightExtraStock501
import RightExtraStock502
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_184 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s) (s-2,s-6) (s-4,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-3) (0,3)) (add45 (s-4,s-3) (2,-3)) (s-4,s-3) := by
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
      convert rightExtraStockStep_113 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_112 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_111 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_185 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s) (s-2,s-6) (s-4,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-2) (0,2)) (add45 (s-4,s-2) (2,-4)) (s-4,s-2) := by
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
      convert rightExtraStockStep_114 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_186 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s) (s-2,s-6) (s-3,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-3,s-3) (-1,3)) (add45 (s-3,s-3) (1,-3)) (s-3,s-3) := by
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
      convert rightExtraStockStep_109 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_110 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_187 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-7) (s-5,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-5,s-3) (1,4)) (add45 (s-5,s-3) (2,-4)) (s-5,s-3) := by
    refine stepBridge102 (z:=(s-5,s-3)) (w:=(1,4)) (q:=(2,-4))
      (u:=(1,4)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_120 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_123 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_122 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_121 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_188 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-7) (s-5,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-5,s-2) (1,3)) (add45 (s-5,s-2) (2,-5)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(1,3)) (q:=(2,-5))
      (u:=(1,3)) (v:=(1,-6)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-6)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_116 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_119 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_118 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_117 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_115 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_189 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-7) (s-5,s-1) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-5,s-1) (1,2)) (add45 (s-5,s-1) (2,-6)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(1,2)) (q:=(2,-6))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_128 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_129 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_190 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-7) (s-4,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-3) (0,4)) (add45 (s-4,s-3) (1,-4)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(0,4)) (q:=(1,-4))
      (u:=(0,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_126 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_125 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_124 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_191 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-7) (s-4,s-1) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (1,-6)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(1,-6))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_127 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_192 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-5) (s-5,s-4) := by
  have id : lane96_829∈topBook96.toList := by decide
  have room : room96 n (s-4,s-5) lane96_829 := by simp [room96,lane96_829];omega
  have pay : 2*((s-4,s-5):P45).2+lane96_829.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_829];omega
  have got := topWin96 (z:=(s-4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_829,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_193 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-5) (s-5,s-2) := by
  have id : lane96_841∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_841 := by simp [room96,lane96_841];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_841.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_841];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_841,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_194 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-5) (s-4,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-2) (0,3)) (add45 (s-4,s-2) (1,-3)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(0,3)) (q:=(1,-3))
      (u:=(1,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-3)=[(-1,0),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_139 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_141 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_195 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-3,s-3) (s-5,s-2) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_243.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_196 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-2,s-3) (s-4,s-2) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_541.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_197 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-4,s+1) (s-2,s-2) (s-5,s-1) := by
  have id : lane96_237∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_237 := by simp [room96,lane96_237];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_237.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_237];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_237,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_198 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s-1) (s-1,s-5) (s-3,s-4) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-4,s-3) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-4,s-3):P45).2+lane96_541.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-4,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_199 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s-1) (s+1,s) (s-4,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-4) (1,3)) (add45 (s-4,s-4) (5,4)) (s-4,s-4) := by
    refine stepBridge102 (z:=(s-4,s-4)) (w:=(1,3)) (q:=(5,4))
      (u:=(1,3)) (v:=(-4,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-4,4)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_134 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_131 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_133 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_132 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_135 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_130 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_200 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s-1) (s+1,s) (s-4,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-3) (1,2)) (add45 (s-4,s-3) (5,3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(1,2)) (q:=(5,3))
      (u:=(1,2)) (v:=(2,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,0)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_137 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_136 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_201 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s-1) (s+1,s) (s-2,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-4) (-1,3)) (add45 (s-2,s-4) (3,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(-1,3)) (q:=(3,4))
      (u:=(0,2)) (v:=(3,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (3,4)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_174 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_172 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_173 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_171 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_202 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s) (s-2,s-4) (s-4,s-3) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_243.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_203 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s+1) (s-2,s+2) (s-4,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-3) (1,4)) (add45 (s-4,s-3) (2,5)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(1,4)) (q:=(2,5))
      (u:=(1,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_147 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_146 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_204 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s+1) (s-2,s+2) (s-4,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-2) (1,3)) (add45 (s-4,s-2) (2,4)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(1,3)) (q:=(2,4))
      (u:=(1,3)) (v:=(2,0)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (2,0)=[(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_153 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_152 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_149 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_205 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s+1) (s-2,s+2) (s-4,s-1) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-4,s-1) (1,2)) (add45 (s-4,s-1) (2,3)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(1,2)) (q:=(2,3))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_151 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_206 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s+1) (s-2,s+2) (s-3,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-3,s-3) (0,4)) (add45 (s-3,s-3) (1,5)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(0,4)) (q:=(1,5))
      (u:=(0,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_144 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_143 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_142 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_207 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-3,s+1) (s-2,s+2) (s-3,s-1) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (1,3)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(1,3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_207

end OMA.S_oeis_a225551.NearWestRecovery
