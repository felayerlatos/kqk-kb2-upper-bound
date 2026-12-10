import SixthWestStock604
import SixthWestStock605
import SixthWestStock606
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_239 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-3) (s-3,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_367.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_240 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-3) (s-1,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_365.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_241 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-3) (s-1,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_79.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_242 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-2,s-3) (s-1,s-5) := by
  have id : lane96_91∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_91 := by simp [room96,lane96_91];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_91.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_91];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_91,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_243 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-2,s-3) (s+1,s-5) := by
  have id : lane96_154∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_154 := by simp [room96,lane96_154];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_154.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_154];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_154,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_244 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-2,s-3) (s+1,s-4) := by
  have id : lane96_380∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_380 := by simp [room96,lane96_380];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_380.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_380];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_380,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_245 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-5) (s-1,s-4) := by
  have id : lane104_582∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_582 := by simp [room96,lane104_582];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_582.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_582];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_582,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_246 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s-2,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-5) (1,4)) (add45 (s-2,s-5) (3,2)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(1,4)) (q:=(3,2))
      (u:=(1,4)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_146 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_147 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_247 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s-2,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (3,1)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(3,1))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_132 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_131 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_130 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_248 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s-1,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-4) (0,3)) (add45 (s-1,s-4) (2,1)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,3)) (q:=(2,1))
      (u:=(1,2)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_149 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_249 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s,s-5) (-1,4)) (add45 (s,s-5) (1,2)) (s,s-5) := by
    refine stepBridge102 (z:=(s,s-5)) (w:=(-1,4)) (q:=(1,2))
      (u:=(-1,3)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_109 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_108 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_107 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_250 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s-3,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-6) (2,5)) (add45 (s-3,s-6) (7,2)) (s-3,s-6) := by
    refine stepBridge102 (z:=(s-3,s-6)) (w:=(2,5)) (q:=(7,2))
      (u:=(2,5)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,5) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_124 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_127 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_126 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_251 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s-3,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-5) (2,4)) (add45 (s-3,s-5) (7,1)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(2,4)) (q:=(7,1))
      (u:=(2,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_123 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_122 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_121 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_252 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s-2,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-6) (1,5)) (add45 (s-2,s-6) (6,2)) (s-2,s-6) := by
    refine stepBridge102 (z:=(s-2,s-6)) (w:=(1,5)) (q:=(6,2))
      (u:=(1,5)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,5) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_133 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_136 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_135 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_253 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s-2,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-5) (1,4)) (add45 (s-2,s-5) (6,1)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(1,4)) (q:=(6,1))
      (u:=(1,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_129 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_128 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_125 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_254 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s-1,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-6) (0,5)) (add45 (s-1,s-6) (5,2)) (s-1,s-6) := by
    refine stepBridge102 (z:=(s-1,s-6)) (w:=(0,5)) (q:=(5,2))
      (u:=(0,5)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,5) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_139 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_141 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_140 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_255 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s-1,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-5) (0,4)) (add45 (s-1,s-5) (5,1)) (s-1,s-5) := by
    refine stepBridge102 (z:=(s-1,s-5)) (w:=(0,4)) (q:=(5,1))
      (u:=(0,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_138 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_137 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_134 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_256 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s,s-6) := by
  have id : lane104_172∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_172 := by simp [room96,lane104_172];omega
  have pay : 2*((s,s-6):P45).2+lane104_172.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_172];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_172,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_257 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s,s-5) := by
  have id : lane104_948∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_948 := by simp [room96,lane104_948];omega
  have pay : 2*((s,s-5):P45).2+lane104_948.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_948];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_948,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_258 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s+1,s-6) := by
  have id : lane104_950∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_950 := by simp [room96,lane104_950];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_950.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_950];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_950,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_259 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+4,s-4) (s+1,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s+1,s-5) (-2,4)) (add45 (s+1,s-5) (3,1)) (s+1,s-5) := by
    refine stepBridge102 (z:=(s+1,s-5)) (w:=(-2,4)) (q:=(3,1))
      (u:=(-2,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_144 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_143 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_142 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_260 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-2) (s-2,s) (s-1,s-5) := by
  have id : lane96_221∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_221 := by simp [room96,lane96_221];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_221.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_221];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_221,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_261 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-2) (s-2,s) (s,s-5) := by
  have id : lane96_41∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_41 := by simp [room96,lane96_41];omega
  have pay : 2*((s,s-5):P45).2+lane96_41.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_41];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_41,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_262 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-2) (s-2,s) (s,s-4) := by
  have id : lane96_763∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_763 := by simp [room96,lane96_763];omega
  have pay : 2*((s,s-4):P45).2+lane96_763.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_763];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_763,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_262

end OMA.S_oeis_a225551.NearWestRecovery
