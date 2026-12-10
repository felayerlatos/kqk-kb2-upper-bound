import RightStock509
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_553 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s+1,s-3) (s,s-5) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s,s-5) (-1,5)) (add45 (s,s-5) (1,2)) (s,s-5) := by
    refine stepBridge102 (z:=(s,s-5)) (w:=(-1,5)) (q:=(1,2))
      (u:=(0,4)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_287 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_286 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_285 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_554 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-3,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_239.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_555 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-3,s) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s,s-3):P45).2+lane96_205.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_556 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-2,s-2) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-2,s-2) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-2,s-2):P45).2+lane96_241.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-2,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_557 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+4,s) (s+3,s-2) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s+3,s-2) (-3,0)) (add45 (s+3,s-2) (1,2)) (s+3,s-2) := by
    refine stepBridge102 (z:=(s+3,s-2)) (w:=(-3,0)) (q:=(1,2))
      (u:=(-2,0)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,0) (1,2)=[(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_288 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_558 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-2,s-4) := by
  have id : lane104_269∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_269 := by simp [room96,lane104_269];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_269.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_269];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_269,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_559 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-2,s-3) := by
  have id : lane104_531∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_531 := by simp [room96,lane104_531];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_531.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_531];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_531,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_560 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-2,s-2) := by
  have id : lane104_527∈topBook104.toList := by decide
  have room : room96 n (s-2,s-2) lane104_527 := by simp [room96,lane104_527];omega
  have pay : 2*((s-2,s-2):P45).2+lane104_527.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_527];omega
  have got := topWin104 (z:=(s-2,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_527,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_561 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-1,s-4) := by
  have id : lane104_135∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_135 := by simp [room96,lane104_135];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_135.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_135];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_135,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_562 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-3,s) (s-1,s-3) := by
  have id : lane104_517∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_517 := by simp [room96,lane104_517];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_517.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_517];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_517,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_563 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-2,s) (s-1,s-4) := by
  have id : lane104_233∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_233 := by simp [room96,lane104_233];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_233.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_233];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_233,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_564 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-2,s) (s,s-4) := by
  have id : lane104_409∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_409 := by simp [room96,lane104_409];omega
  have pay : 2*((s,s-4):P45).2+lane104_409.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_409];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_409,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_565 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-2,s) (s,s-3) := by
  have id : lane104_545∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_545 := by simp [room96,lane104_545];omega
  have pay : 2*((s,s-3):P45).2+lane104_545.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_545];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_545,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_566 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s-1,s-5) (s+1,s-4) := by
  have id : lane96_198∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_198 := by simp [room96,lane96_198];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_198.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_198];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_198,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_567 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-3) (s-3,s-5) := by
  have id : lane104_101∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_101 := by simp [room96,lane104_101];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_101.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_101];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_101,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_568 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-3) (s-3,s-4) := by
  have id : lane104_159∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_159 := by simp [room96,lane104_159];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_159.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_159];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_159,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_569 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-3) (s-2,s-5) := by
  have id : lane104_113∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_113 := by simp [room96,lane104_113];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_113.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_113];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_113,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_570 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-3) (s-2,s-4) := by
  have id : lane104_67∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_67 := by simp [room96,lane104_67];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_67.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_67];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_67,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_571 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-3) (s-1,s-4) := by
  have id : lane104_51∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_51 := by simp [room96,lane104_51];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_51.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_51];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_51,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_572 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-3) (s,s-5) := by
  have id : lane104_92∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_92 := by simp [room96,lane104_92];omega
  have pay : 2*((s,s-5):P45).2+lane104_92.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_92];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_92,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_573 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s-2) (s-2,s-4) := by
  have id : lane96_181∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_181 := by simp [room96,lane96_181];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_181.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_181];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_181,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_574 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s-2) (s-2,s-3) := by
  have id : lane104_1025∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_1025 := by simp [room96,lane104_1025];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_1025.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_1025];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1025,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_575 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s-2) (s-1,s-4) := by
  have id : lane104_983∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_983 := by simp [room96,lane104_983];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_983.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_983];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_983,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_576 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+2,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-1,s-3) (1,2)) (add45 (s-1,s-3) (3,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,2)) (q:=(3,1))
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

#print axioms rightStockStep_576

end OMA.S_oeis_a225551.NearWestRecovery
