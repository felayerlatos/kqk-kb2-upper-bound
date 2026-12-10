import SixthWestStock606
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_263 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-3,s-4) := by
  have id : lane96_113∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_113 := by simp [room96,lane96_113];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_113.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_113];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_113,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_264 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-1,s-4) := by
  have id : lane96_85∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_85 := by simp [room96,lane96_85];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_85.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_85];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_265 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-4,s-2) (s-1,s-3) := by
  have id : lane96_109∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_109 := by simp [room96,lane96_109];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_109.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_109];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_109,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_266 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-6) := by
  have id : lane104_455∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_455 := by simp [room96,lane104_455];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_455.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_455];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_455,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_267 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-2,s-4) := by
  have id : lane104_345∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_345 := by simp [room96,lane104_345];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_345.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_345];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_345,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_268 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-1,s-6) := by
  have id : lane104_447∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_447 := by simp [room96,lane104_447];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_447.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_447];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_447,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_269 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s-1,s-5) := by
  have id : lane104_917∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_917 := by simp [room96,lane104_917];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_917.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_917];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_917,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_270 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-4) := by
  have id : lane104_227∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_227 := by simp [room96,lane104_227];omega
  have pay : 2*((s,s-4):P45).2+lane104_227.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_227];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_271 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s-3,s-2) (s,s-3) := by
  have id : lane104_335∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_335 := by simp [room96,lane104_335];omega
  have pay : 2*((s,s-3):P45).2+lane104_335.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_335];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_335,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_272 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s,s-2) (s-1,s-4) := by
  have id : lane104_71∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_71 := by simp [room96,lane104_71];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_71.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_71];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_71,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_273 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s,s-2) (s+1,s-4) := by
  have id : lane104_70∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_70 := by simp [room96,lane104_70];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_70.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_70];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_70,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_274 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+2,s-5) (s,s-4) := by
  have id : lane96_58∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_58 := by simp [room96,lane96_58];omega
  have pay : 2*((s,s-4):P45).2+lane96_58.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_58];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_58,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_275 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+4,s-3) (s-3,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-5) (3,4)) (add45 (s-3,s-5) (7,2)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(3,4)) (q:=(7,2))
      (u:=(3,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_156 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_155 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_276 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+4,s-3) (s-3,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-4) (3,3)) (add45 (s-3,s-4) (7,1)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(3,3)) (q:=(7,1))
      (u:=(3,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_153 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_152 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_151 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_277 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+4,s-3) (s-2,s-5) := by
  have id : lane104_661∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_661 := by simp [room96,lane104_661];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_661.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_661];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_661,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_278 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+4,s-3) (s-1,s-5) := by
  have id : lane104_435∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_435 := by simp [room96,lane104_435];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_435.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_435];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_435,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_279 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+4,s-3) (s-1,s-4) := by
  have id : lane104_471∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_471 := by simp [room96,lane104_471];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_471.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_471];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_471,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_280 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+5,s-4) (s-1,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-6) (1,5)) (add45 (s-1,s-6) (6,2)) (s-1,s-6) := by
    refine stepBridge102 (z:=(s-1,s-6)) (w:=(1,5)) (q:=(6,2))
      (u:=(1,5)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,5) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_160 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_162 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_161 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_281 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+5,s-4) (s-1,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-5) (1,4)) (add45 (s-1,s-5) (6,1)) (s-1,s-5) := by
    refine stepBridge102 (z:=(s-1,s-5)) (w:=(1,4)) (q:=(6,1))
      (u:=(1,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_159 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_158 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_157 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_282 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+5,s-4) (s,s-6) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s,s-6) (0,5)) (add45 (s,s-6) (5,2)) (s,s-6) := by
    refine stepBridge102 (z:=(s,s-6)) (w:=(0,5)) (q:=(5,2))
      (u:=(0,5)) (v:=(0,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,5) (0,2)=[(1,0),(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_166 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_164 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_165 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_163 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_283 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+5,s-4) (s+1,s-6) := by
  have id : lane104_172∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_172 := by simp [room96,lane104_172];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_172.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_172];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_172,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_284 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s,s-1) (s+5,s-4) (s+1,s-5) := by
  have id : lane104_948∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_948 := by simp [room96,lane104_948];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_948.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_948];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_948,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_285 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s+1,s-3) (s+5,s) (s,s-6) := by
  have id : lane104_429∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_429 := by simp [room96,lane104_429];omega
  have pay : 2*((s,s-6):P45).2+lane104_429.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_429];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_286 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s+1,s-3) (s+5,s) (s+1,s-6) := by
  have id : lane104_426∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_426 := by simp [room96,lane104_426];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_426.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_426];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_426,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_286

end OMA.S_oeis_a225551.NearWestRecovery
