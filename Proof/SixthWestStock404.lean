import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_385 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-4) (s+2,s-5) := by
  have id : lane104_170∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_170 := by simp [room96,lane104_170];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_170.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_170];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_170,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_386 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-4) (s+4,s-6) := by
  have id : lane104_722∈topBook104.toList := by decide
  have room : room96 n (s+4,s-6) lane104_722 := by simp [room96,lane104_722];omega
  have pay : 2*((s+4,s-6):P45).2+lane104_722.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_722];omega
  have got := topWin104 (z:=(s+4,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_722,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_387 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-3) (s+2,s-5) := by
  have id : lane104_474∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_474 := by simp [room96,lane104_474];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_474.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_474];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_474,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_388 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-3) (s+2,s-4) := by
  have id : lane104_704∈topBook104.toList := by decide
  have room : room96 n (s+2,s-4) lane104_704 := by simp [room96,lane104_704];omega
  have pay : 2*((s+2,s-4):P45).2+lane104_704.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_704];omega
  have got := topWin104 (z:=(s+2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_704,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_389 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-3) (s+4,s-5) := by
  have id : lane104_696∈topBook104.toList := by decide
  have room : room96 n (s+4,s-5) lane104_696 := by simp [room96,lane104_696];omega
  have pay : 2*((s+4,s-5):P45).2+lane104_696.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_696];omega
  have got := topWin104 (z:=(s+4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_696,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_390 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-2) (s+3,s-5) := by
  have id : lane104_2∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_2 := by simp [room96,lane104_2];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_2.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_2];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_2,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_391 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-2) (s+3,s-3) := by
  have id : lane104_102∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_102 := by simp [room96,lane104_102];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_102.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_102];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_102,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_392 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+1,s) (s+5,s-2) (s+4,s-5) := by
  have id : lane104_166∈topBook104.toList := by decide
  have room : room96 n (s+4,s-5) lane104_166 := by simp [room96,lane104_166];omega
  have pay : 2*((s+4,s-5):P45).2+lane104_166.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_166];omega
  have got := topWin104 (z:=(s+4,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_166,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_393 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s-8) (s+3,s-5) := by
  have id : lane96_678∈topBook96.toList := by decide
  have room : room96 n (s+3,s-5) lane96_678 := by simp [room96,lane96_678];omega
  have pay : 2*((s+3,s-5):P45).2+lane96_678.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_678];omega
  have got := topWin96 (z:=(s+3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_678,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_394 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s-8) (s+3,s-4) := by
  have id : lane96_726∈topBook96.toList := by decide
  have room : room96 n (s+3,s-4) lane96_726 := by simp [room96,lane96_726];omega
  have pay : 2*((s+3,s-4):P45).2+lane96_726.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_726];omega
  have got := topWin96 (z:=(s+3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_726,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_395 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s-8) (s+4,s-6) := by
  have id : lane96_728∈topBook96.toList := by decide
  have room : room96 n (s+4,s-6) lane96_728 := by simp [room96,lane96_728];omega
  have pay : 2*((s+4,s-6):P45).2+lane96_728.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_728];omega
  have got := topWin96 (z:=(s+4,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_728,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_396 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s+2,s-1) (s+5,s-8) (s+4,s-4) := by
  have id : lane96_684∈topBook96.toList := by decide
  have room : room96 n (s+4,s-4) lane96_684 := by simp [room96,lane96_684];omega
  have pay : 2*((s+4,s-4):P45).2+lane96_684.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_684];omega
  have got := topWin96 (z:=(s+4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_684,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_396

end OMA.S_oeis_a225551.NearWestRecovery
