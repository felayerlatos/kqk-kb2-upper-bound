import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_0 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-4,s-6) := by
  have id : lane104_691∈topBook104.toList := by decide
  have room : room96 n (s-4,s-6) lane104_691 := by simp [room96,lane104_691];omega
  have pay : 2*((s-4,s-6):P45).2+lane104_691.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_691];omega
  have got := topWin104 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_691,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_1 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-4,s-4) := by
  have id : lane104_701∈topBook104.toList := by decide
  have room : room96 n (s-4,s-4) lane104_701 := by simp [room96,lane104_701];omega
  have pay : 2*((s-4,s-4):P45).2+lane104_701.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_701];omega
  have got := topWin104 (z:=(s-4,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_701,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_2 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-3,s-6) := by
  have id : lane96_165∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_165 := by simp [room96,lane96_165];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_165.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_165];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_3 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-6) := by
  have id : lane104_673∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_673 := by simp [room96,lane104_673];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_673.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_673];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_673,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_4 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-5) := by
  have id : lane104_547∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_547 := by simp [room96,lane104_547];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_547.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_547];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_5 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-4) := by
  have id : lane104_685∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_685 := by simp [room96,lane104_685];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_685.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_685];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_685,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_6 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-5) (s-4,s-4) := by
  have id : lane104_605∈topBook104.toList := by decide
  have room : room96 n (s-4,s-4) lane104_605 := by simp [room96,lane104_605];omega
  have pay : 2*((s-4,s-4):P45).2+lane104_605.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_605];omega
  have got := topWin104 (z:=(s-4,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_605,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_7 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-5) (s-2,s-4) := by
  have id : lane96_53∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_53 := by simp [room96,lane96_53];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_53.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_53];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_53,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_8 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-3,s-5) := by
  have id : lane104_513∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_513 := by simp [room96,lane104_513];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_513.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_513];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_513,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_9 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-2,s-4) := by
  have id : lane96_337∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_337 := by simp [room96,lane96_337];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_337.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_337];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_337,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_10 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-1,s-5) := by
  have id : lane104_578∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_578 := by simp [room96,lane104_578];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_578.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_578];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_578,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_11 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-1,s-4) := by
  have id : lane104_580∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_580 := by simp [room96,lane104_580];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_580.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_580];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_580,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_12 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s-2,s-6) := by
  have id : lane96_91∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_91 := by simp [room96,lane96_91];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_91.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_91];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_91,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_13 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s,s-6) := by
  have id : lane96_154∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_154 := by simp [room96,lane96_154];omega
  have pay : 2*((s,s-6):P45).2+lane96_154.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_154];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_154,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_14 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s,s-5) := by
  have id : lane96_380∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_380 := by simp [room96,lane96_380];omega
  have pay : 2*((s,s-5):P45).2+lane96_380.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_380];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_380,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_15 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+1,s-4) (s-2,s-5) := by
  have id : lane104_244∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_244 := by simp [room96,lane104_244];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_244.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_244];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_244,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_16 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+1,s-4) (s-1,s-5) := by
  have id : lane104_238∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_238 := by simp [room96,lane104_238];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_238.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_238];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_238,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_17 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s-1,s-6) := by
  have id : lane104_138∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_138 := by simp [room96,lane104_138];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_138.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_138];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_138,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_18 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s-1,s-4) := by
  have id : lane104_68∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_68 := by simp [room96,lane104_68];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_68.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_68];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_68,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_19 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s,s-6) := by
  have id : lane104_140∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_140 := by simp [room96,lane104_140];omega
  have pay : 2*((s,s-6):P45).2+lane104_140.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_140];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_140,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_20 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-3,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_367.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_21 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_365.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_22 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_79.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_23 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-6) := by
  have id : lane104_85∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_85 := by simp [room96,lane104_85];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_85.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_85];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_23

end OMA.S_oeis_a225551.NearWestRecovery
