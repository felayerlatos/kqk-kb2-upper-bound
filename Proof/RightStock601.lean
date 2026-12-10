import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_24 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s,s-6) := by
  have id : lane104_140∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_140 := by simp [room96,lane104_140];omega
  have pay : 2*((s,s-6):P45).2+lane104_140.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_140];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_140,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_25 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-2,s-6) := by
  have id : lane96_67∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_67 := by simp [room96,lane96_67];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_67.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_67];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_67,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_26 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-2,s-5) := by
  have id : lane104_247∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_247 := by simp [room96,lane104_247];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_247.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_247];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_247,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_27 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-2,s-4) := by
  have id : lane104_249∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_249 := by simp [room96,lane104_249];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_249.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_249];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_249,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_28 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-1,s-5) := by
  have id : lane104_226∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_226 := by simp [room96,lane104_226];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_226.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_226];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_226,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_29 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-1,s-4) := by
  have id : lane104_334∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_334 := by simp [room96,lane104_334];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_334.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_334];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_334,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_30 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s,s-6) := by
  have id : lane104_916∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_916 := by simp [room96,lane104_916];omega
  have pay : 2*((s,s-6):P45).2+lane104_916.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_916];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_916,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_31 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s,s-4) := by
  have id : lane104_250∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_250 := by simp [room96,lane104_250];omega
  have pay : 2*((s,s-4):P45).2+lane104_250.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_250];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_250,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_32 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-2) (s,s-5) := by
  have id : lane96_114∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_114 := by simp [room96,lane96_114];omega
  have pay : 2*((s,s-5):P45).2+lane96_114.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_114];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_114,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_33 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-2) (s+1,s-5) := by
  have id : lane96_210∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_210 := by simp [room96,lane96_210];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_210.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_210];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_210,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_34 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-1) (s,s-4) := by
  have id : lane96_226∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_226 := by simp [room96,lane96_226];omega
  have pay : 2*((s,s-4):P45).2+lane96_226.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_226];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_226,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_35 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-1) (s+1,s-4) := by
  have id : lane96_228∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_228 := by simp [room96,lane96_228];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_228.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_228];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_228,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_36 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+3,s-1) (s+2,s-3) := by
  have id : lane104_830∈topBook104.toList := by decide
  have room : room96 n (s+2,s-3) lane104_830 := by simp [room96,lane104_830];omega
  have pay : 2*((s+2,s-3):P45).2+lane104_830.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_830];omega
  have got := topWin104 (z:=(s+2,s-3)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_830,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_37 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-3,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_367.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_38 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_365.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_39 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s-4,s-3) (s-1,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_79.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_40 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-6) := by
  have id : lane104_85∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_85 := by simp [room96,lane104_85];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_85.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_85];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_41 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-3,s-5) := by
  have id : lane104_797∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_797 := by simp [room96,lane104_797];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_797.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_797];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_797,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_42 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-1) (s,s-4) (s-1,s-6) := by
  have id : lane104_48∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_48 := by simp [room96,lane104_48];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_48.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_48];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_48,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_43 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-5) := by
  have id : lane104_1027∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_1027 := by simp [room96,lane104_1027];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_1027.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1027];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1027,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_44 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s-2,s-4) := by
  have id : lane104_1029∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_1029 := by simp [room96,lane104_1029];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_1029.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1029];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1029,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_45 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+1,s-3) (s,s-5) := by
  have id : lane104_52∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_52 := by simp [room96,lane104_52];omega
  have pay : 2*((s,s-5):P45).2+lane104_52.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_52];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_52,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_46 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+2,s-1) (s-1,s-5) := by
  have id : lane96_61∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_61 := by simp [room96,lane96_61];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_61.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_61];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_61,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_47 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s,s-2) (s+2,s-1) (s,s-5) := by
  have id : lane96_30∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_30 := by simp [room96,lane96_30];omega
  have pay : 2*((s,s-5):P45).2+lane96_30.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_30];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_30,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_47

end OMA.S_oeis_a225551.NearWestRecovery
