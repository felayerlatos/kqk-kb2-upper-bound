import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_96 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s+1) (s-2,s-4) (s-3,s-2) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_241.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_97 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s-1,s-6) := by
  have id : lane104_138∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_138 := by simp [room96,lane104_138];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_138.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_138];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_138,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_98 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s-1,s-4) := by
  have id : lane104_68∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_68 := by simp [room96,lane104_68];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_68.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_68];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_68,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_99 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s,s-6) := by
  have id : lane104_140∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_140 := by simp [room96,lane104_140];omega
  have pay : 2*((s,s-6):P45).2+lane104_140.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_140];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_140,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_100 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-3,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_367.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_101 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_365.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_102 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_79.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_103 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-6) := by
  have id : lane104_85∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_85 := by simp [room96,lane104_85];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_85.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_85];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_104 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-5) := by
  have id : lane104_797∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_797 := by simp [room96,lane104_797];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_797.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_797];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_797,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_105 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-1,s-6) := by
  have id : lane104_48∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_48 := by simp [room96,lane104_48];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_48.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_48];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_48,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_106 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-5) := by
  have id : lane104_1027∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_1027 := by simp [room96,lane104_1027];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_1027.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1027];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1027,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_107 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-4) := by
  have id : lane104_1029∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_1029 := by simp [room96,lane104_1029];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_1029.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1029];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1029,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_108 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s,s-5) := by
  have id : lane104_52∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_52 := by simp [room96,lane104_52];omega
  have pay : 2*((s,s-5):P45).2+lane104_52.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_52];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_52,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_108

end OMA.S_oeis_a225551.NearWestRecovery
