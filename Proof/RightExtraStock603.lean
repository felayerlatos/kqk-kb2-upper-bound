import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_72 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-2) (s-5,s+1) := by
  have id : lane96_125∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_125 := by simp [room96,lane96_125];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_125.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_125];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_125,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_73 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-2) (s-4,s) := by
  have id : lane96_559∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_559 := by simp [room96,lane96_559];omega
  have pay : 2*((s,s-4):P45).2+lane96_559.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_559];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_559,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_74 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-1) (s-6,s) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s,s-6):P45).2+lane96_211.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_75 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-3,s+2) (s-3,s-1) (s-6,s+1) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s+1,s-6) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s+1,s-6):P45).2+lane96_115.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s+1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_76 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-4,s-6) := by
  have id : lane104_691∈topBook104.toList := by decide
  have room : room96 n (s-4,s-6) lane104_691 := by simp [room96,lane104_691];omega
  have pay : 2*((s-4,s-6):P45).2+lane104_691.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_691];omega
  have got := topWin104 (z:=(s-4,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_691,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_77 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-4,s-4) := by
  have id : lane104_701∈topBook104.toList := by decide
  have room : room96 n (s-4,s-4) lane104_701 := by simp [room96,lane104_701];omega
  have pay : 2*((s-4,s-4):P45).2+lane104_701.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_701];omega
  have got := topWin104 (z:=(s-4,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_701,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_78 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-3,s-6) := by
  have id : lane96_165∈topBook96.toList := by decide
  have room : room96 n (s-3,s-6) lane96_165 := by simp [room96,lane96_165];omega
  have pay : 2*((s-3,s-6):P45).2+lane96_165.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_165];omega
  have got := topWin96 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_79 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-6) := by
  have id : lane104_673∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_673 := by simp [room96,lane104_673];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_673.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_673];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_673,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_80 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-5) := by
  have id : lane104_547∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_547 := by simp [room96,lane104_547];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_547.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_547];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_81 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-6,s-7) (s-2,s-4) := by
  have id : lane104_685∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_685 := by simp [room96,lane104_685];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_685.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_685];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_685,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_82 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-3,s-5) := by
  have id : lane104_513∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_513 := by simp [room96,lane104_513];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_513.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_513];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_513,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_83 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-2,s-4) := by
  have id : lane96_337∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_337 := by simp [room96,lane96_337];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_337.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_337];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_337,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_84 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-1,s-5) := by
  have id : lane104_578∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_578 := by simp [room96,lane104_578];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_578.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_578];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_578,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_85 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-5,s-6) (s-1,s-4) := by
  have id : lane104_580∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_580 := by simp [room96,lane104_580];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_580.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_580];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_580,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_86 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s-2,s-6) := by
  have id : lane96_91∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_91 := by simp [room96,lane96_91];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_91.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_91];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_91,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_87 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s,s-6) := by
  have id : lane96_154∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_154 := by simp [room96,lane96_154];omega
  have pay : 2*((s,s-6):P45).2+lane96_154.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_154];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_154,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_88 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s,s-5) := by
  have id : lane96_380∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_380 := by simp [room96,lane96_380];omega
  have pay : 2*((s,s-5):P45).2+lane96_380.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_380];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_380,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_89 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+1,s-4) (s-2,s-5) := by
  have id : lane104_244∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_244 := by simp [room96,lane104_244];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_244.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_244];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_244,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_90 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+1,s-4) (s-1,s-5) := by
  have id : lane104_238∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_238 := by simp [room96,lane104_238];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_238.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_238];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_238,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_91 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s) (s-2,s-5) (s-4,s-2) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_239.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_92 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s) (s-2,s-5) (s-4,s-1) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_205.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_93 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s) (s-2,s-5) (s-3,s-3) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_241.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_94 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s+1) (s-2,s-4) (s-4,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_239.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_95 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s+1) (s-2,s-4) (s-4,s) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s,s-4):P45).2+lane96_205.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_95

end OMA.S_oeis_a225551.NearWestRecovery
