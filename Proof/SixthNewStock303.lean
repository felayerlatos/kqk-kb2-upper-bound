import SixthNewStock402
import SixthNewStock403
import SixthNewStock404
import SixthNewStock405
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_251 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+2,s) (s,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-3) (-1,3)) (add45 (s,s-3) (2,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,3)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_151 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_147 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_252 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+2,s) (s+1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-3) (-2,3)) (add45 (s+1,s-3) (1,3)) (s+1,s-3) := by
    refine stepBridge102 (z:=(s+1,s-3)) (w:=(-2,3)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_149 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_253 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+4,s-1) (s+1,s-3) := by
  have id : lane104_1074∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_1074 := by simp [room96,lane104_1074];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_1074.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_1074];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1074,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_254 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+4,s-1) (s+1,s-2) := by
  have id : lane104_1076∈topBook104.toList := by decide
  have room : room96 n (s+1,s-2) lane104_1076 := by simp [room96,lane104_1076];omega
  have pay : 2*((s+1,s-2):P45).2+lane104_1076.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_1076];omega
  have got := topWin104 (z:=(s+1,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1076,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_255 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s) (s+4,s-1) (s+3,s-3) := by
  have id : lane104_1078∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_1078 := by simp [room96,lane104_1078];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_1078.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_1078];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1078,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_256 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-2,s-6) (s-4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-3) (3,4)) (add45 (s-4,s-3) (2,-3)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(3,4)) (q:=(2,-3))
      (u:=(2,3)) (v:=(2,-3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (2,-3)=[(1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_118 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_116 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_119 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_117 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_114 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_113 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_257 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-2,s-6) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (3,3)) (add45 (s-4,s-2) (2,-4)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(3,3)) (q:=(2,-4))
      (u:=(3,3)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,3) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_135 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_139 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_136 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_258 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-2,s-6) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (3,2)) (add45 (s-4,s-1) (2,-5)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(3,2)) (q:=(2,-5))
      (u:=(3,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,2) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_141 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_143 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_142 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_259 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-2,s-6) (s-3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-3) (2,4)) (add45 (s-3,s-3) (1,-3)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(2,4)) (q:=(1,-3))
      (u:=(1,3)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_115 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_119 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_117 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_116 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_260 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-2,s-6) (s-3,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-1) (2,2)) (add45 (s-3,s-1) (1,-5)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(2,2)) (q:=(1,-5))
      (u:=(2,2)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_137 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_261 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-1,s-2) (s-4,s-1) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_211.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_262 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-1,s-2) (s-4,s) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-4):P45).2+lane96_115.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_263 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-1,s-1) (s-4,s) := by
  have id : lane96_129∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_129 := by simp [room96,lane96_129];omega
  have pay : 2*((s,s-4):P45).2+lane96_129.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_129];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_129,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_264 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s+1) (s-1,s-1) (s-4,s+1) := by
  have id : lane96_127∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_127 := by simp [room96,lane96_127];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_127.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_127];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_127,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_265 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s+5,s) (s+2,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-2) (-2,1)) (add45 (s+2,s-2) (3,2)) (s+2,s-2) := by
    refine stepBridge102 (z:=(s+2,s-2)) (w:=(-2,1)) (q:=(3,2))
      (u:=(-2,1)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,1) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_153 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_152 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_266 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s+5,s) (s+3,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-1) (-3,0)) (add45 (s+3,s-1) (2,1)) (s+3,s-1) := by
    refine stepBridge102 (z:=(s+3,s-1)) (w:=(-3,0)) (q:=(2,1))
      (u:=(-2,-1)) (v:=(2,1)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,-1) (2,1)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_167 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_267 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-1,s) (s,s-3) := by
  have id : lane96_35∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_35 := by simp [room96,lane96_35];omega
  have pay : 2*((s,s-3):P45).2+lane96_35.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_35];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_35,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_268 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-1,s) (s+1,s-3) := by
  have id : lane96_54∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_54 := by simp [room96,lane96_54];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_54.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_54];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_54,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_269 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+3,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (1,3)) (add45 (s-1,s-3) (4,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,3)) (q:=(4,1))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_156 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_155 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_270 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+3,s-2) (s,s-3) := by
  have id : lane104_244∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_244 := by simp [room96,lane104_244];omega
  have pay : 2*((s,s-3):P45).2+lane104_244.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_244];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_244,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_271 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+3,s-2) (s+1,s-3) := by
  have id : lane104_238∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_238 := by simp [room96,lane104_238];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_238.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_238];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_238,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_272 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-2) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (1,4)) (add45 (s-1,s-4) (6,2)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(1,4)) (q:=(6,2))
      (u:=(1,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_157 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_159 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_158 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_273 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (1,3)) (add45 (s-1,s-3) (6,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,3)) (q:=(6,1))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_156 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_155 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_274 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s+5,s-2) (s,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-4) (0,4)) (add45 (s,s-4) (5,2)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(0,4)) (q:=(5,2))
      (u:=(1,3)) (v:=(5,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (5,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_175 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_169 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_173 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_171 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_176 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_174 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_170 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_168 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_274

end OMA.S_oeis_a225551.NearWestRecovery
