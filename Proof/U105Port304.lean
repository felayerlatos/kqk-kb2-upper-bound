import U102Bridge
import U104ZoneTop
import U105Port405
import U105Port406
import U105Port407

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_275 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-3) (0,2)) (add45 (s+2,s-3) (-4,3)) (s+2,s-3) := by
    refine stepBridge102 (z:=(s+2,s-3)) (w:=(0,2)) (q:=(-4,3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_149 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_276 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-4) (-1,3)) (add45 (s+3,s-4) (-5,4)) (s+3,s-4) := by
    refine stepBridge102 (z:=(s+3,s-4)) (w:=(-1,3)) (q:=(-5,4))
      (u:=(-1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_146 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_143 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_277 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-3) (-1,2)) (add45 (s+3,s-3) (-5,3)) (s+3,s-3) := by
    refine stepBridge102 (z:=(s+3,s-3)) (w:=(-1,2)) (q:=(-5,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_151 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_152 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_278 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+4,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-4) (-2,3)) (add45 (s+4,s-4) (-6,4)) (s+4,s-4) := by
    refine stepBridge102 (z:=(s+4,s-4)) (w:=(-2,3)) (q:=(-6,4))
      (u:=(-2,3)) (v:=(-3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,3) (-3,1)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_144 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_147 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_279 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-3) (-2,2)) (add45 (s+4,s-3) (-6,3)) (s+4,s-3) := by
    refine stepBridge102 (z:=(s+4,s-3)) (w:=(-2,2)) (q:=(-6,3))
      (u:=(-2,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,2) (1,3)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_157 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_155 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_153 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_280 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-2) (-2,1)) (add45 (s+4,s-2) (-6,2)) (s+4,s-2) := by
    refine stepBridge102 (z:=(s+4,s-2)) (w:=(-2,1)) (q:=(-6,2))
      (u:=(-2,1)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,1) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_156 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_281 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s+1,s) (s+2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-4) (0,3)) (add45 (s+2,s-4) (-1,4)) (s+2,s-4) := by
    refine stepBridge102 (z:=(s+2,s-4)) (w:=(0,3)) (q:=(-1,4))
      (u:=(1,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,4)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_163 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_161 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_162 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_282 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s+1,s) (s+3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-4) (-1,3)) (add45 (s+3,s-4) (-2,4)) (s+3,s-4) := by
    refine stepBridge102 (z:=(s+3,s-4)) (w:=(-1,3)) (q:=(-2,4))
      (u:=(-1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_146 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_143 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_283 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s+1,s) (s+3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-3) (-1,2)) (add45 (s+3,s-3) (-2,3)) (s+3,s-3) := by
    refine stepBridge102 (z:=(s+3,s-3)) (w:=(-1,2)) (q:=(-2,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_151 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_152 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_284 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s-2,s-2) (s-1,s-4) := by
  have id : lane104_201∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_201 := by simp [room96,lane104_201];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_201.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_201];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_201,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_285 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s-2,s-2) (s+1,s-4) := by
  have id : lane104_115∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_115 := by simp [room96,lane104_115];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_115.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_115];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_286 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s-2,s-2) (s+1,s-3) := by
  have id : lane104_165∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_165 := by simp [room96,lane104_165];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_165.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_165];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_287 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s,s-2) (s+2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-3) (0,3)) (add45 (s+2,s-3) (-2,1)) (s+2,s-3) := by
    refine stepBridge102 (z:=(s+2,s-3)) (w:=(0,3)) (q:=(-2,1))
      (u:=(-1,2)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_127 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_126 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_125 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_288 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s,s-2) (s+3,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-3) (-1,3)) (add45 (s+3,s-3) (-3,1)) (s+3,s-3) := by
    refine stepBridge102 (z:=(s+3,s-3)) (w:=(-1,3)) (q:=(-3,1))
      (u:=(-1,3)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_159 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_160 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_158 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_289 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s,s) (s+1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-3) (1,3)) (add45 (s+1,s-3) (-1,3)) (s+1,s-3) := by
    refine stepBridge102 (z:=(s+1,s-3)) (w:=(1,3)) (q:=(-1,3))
      (u:=(1,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,3)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_141 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_290 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s) (s,s) (s+2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-3) (0,3)) (add45 (s+2,s-3) (-2,3)) (s+2,s-3) := by
    refine stepBridge102 (z:=(s+2,s-3)) (w:=(0,3)) (q:=(-2,3))
      (u:=(0,2)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-2,3)=[(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_139 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_142 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_291 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s-1) (s-2,s) (s,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-1) (3,0)) (add45 (s,s-1) (-2,1)) (s,s-1) := by
    refine stepBridge102 (z:=(s,s-1)) (w:=(3,0)) (q:=(-2,1))
      (u:=(2,0)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,0) (-2,1)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_137 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_292 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s-1) (s-2,s) (s+1,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-2) (2,1)) (add45 (s+1,s-2) (-3,2)) (s+1,s-2) := by
    refine stepBridge102 (z:=(s+1,s-2)) (w:=(2,1)) (q:=(-3,2))
      (u:=(2,1)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-3,1)=[(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_164 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_165 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_166 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_293 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s-1) (s+1,s) (s+2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-4) (1,3)) (add45 (s+2,s-4) (-1,4)) (s+2,s-4) := by
    refine stepBridge102 (z:=(s+2,s-4)) (w:=(1,3)) (q:=(-1,4))
      (u:=(1,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,4)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_163 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_161 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_162 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_294 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s-1) (s+1,s) (s+2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-3) (1,2)) (add45 (s+2,s-3) (-1,3)) (s+2,s-3) := by
    refine stepBridge102 (z:=(s+2,s-3)) (w:=(1,2)) (q:=(-1,3))
      (u:=(1,2)) (v:=(-1,-2)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,-2)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_167 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_295 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s-1) (s+1,s) (s+3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+3,s-4) (0,3)) (add45 (s+3,s-4) (-2,4)) (s+3,s-4) := by
    refine stepBridge102 (z:=(s+3,s-4)) (w:=(0,3)) (q:=(-2,4))
      (u:=(0,3)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_171 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_168 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_170 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_169 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_296 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s-1) (s+1,s) (s+4,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-4) (-1,3)) (add45 (s+4,s-4) (-3,4)) (s+4,s-4) := by
    refine stepBridge102 (z:=(s+4,s-4)) (w:=(-1,3)) (q:=(-3,4))
      (u:=(-1,3)) (v:=(3,-2)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (3,-2)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_173 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_175 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_177 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_176 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_174 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_172 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_297 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s) (s,s) (s+1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-3) (2,3)) (add45 (s+1,s-3) (-1,3)) (s+1,s-3) := by
    refine stepBridge102 (z:=(s+1,s-3)) (w:=(2,3)) (q:=(-1,3))
      (u:=(1,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,3)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_141 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_298 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s) (s,s) (s+2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+2,s-3) (1,3)) (add45 (s+2,s-3) (-2,3)) (s+2,s-3) := by
    refine stepBridge102 (z:=(s+2,s-3)) (w:=(1,3)) (q:=(-2,3))
      (u:=(0,2)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-2,3)=[(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_139 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_142 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms port105_298

end OMA.S_oeis_a225551.SolUpper105
