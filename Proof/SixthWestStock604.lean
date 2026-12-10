import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_96 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-2,s-3) (s-1,s-5) := by
  have id : lane104_53∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_53 := by simp [room96,lane104_53];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_53.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_53];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_53,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_97 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-2,s-3) (s,s-7) := by
  have id : lane104_1124∈topBook104.toList := by decide
  have room : room96 n (s,s-7) lane104_1124 := by simp [room96,lane104_1124];omega
  have pay : 2*((s,s-7):P45).2+lane104_1124.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1124];omega
  have got := topWin104 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1124,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_98 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-2,s-3) (s,s-6) := by
  have id : lane104_1048∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_1048 := by simp [room96,lane104_1048];omega
  have pay : 2*((s,s-6):P45).2+lane104_1048.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1048];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1048,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_99 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-2,s-3) (s+1,s-5) := by
  have id : lane104_1026∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_1026 := by simp [room96,lane104_1026];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_1026.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1026];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1026,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_100 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-2,s-3) (s+1,s-4) := by
  have id : lane104_1028∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_1028 := by simp [room96,lane104_1028];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_1028.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_1028];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_1028,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_101 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-1,s-3) (s-2,s-6) := by
  have id : lane104_75∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_75 := by simp [room96,lane104_75];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_75.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_75];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_75,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_102 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-1,s-3) (s-2,s-5) := by
  have id : lane104_71∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_71 := by simp [room96,lane104_71];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_71.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_71];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_71,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_103 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-1,s-3) (s,s-6) := by
  have id : lane104_74∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_74 := by simp [room96,lane104_74];omega
  have pay : 2*((s,s-6):P45).2+lane104_74.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_74];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_74,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_104 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-1,s-3) (s,s-5) := by
  have id : lane104_70∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_70 := by simp [room96,lane104_70];omega
  have pay : 2*((s,s-5):P45).2+lane104_70.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_70];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_70,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_105 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-1,s-3) (s+1,s-6) := by
  have id : lane104_94∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_94 := by simp [room96,lane104_94];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_94.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_94];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_94,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_106 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s-1,s-3) (s+1,s-4) := by
  have id : lane104_978∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_978 := by simp [room96,lane104_978];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_978.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_978];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_978,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_107 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s-1,s-6) := by
  have id : lane104_138∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_138 := by simp [room96,lane104_138];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_138.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_138];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_138,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_108 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s-1,s-4) := by
  have id : lane104_68∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_68 := by simp [room96,lane104_68];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_68.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_68];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_68,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_109 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+1,s-3) (s,s-6) := by
  have id : lane104_140∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_140 := by simp [room96,lane104_140];omega
  have pay : 2*((s,s-6):P45).2+lane104_140.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_140];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_140,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_110 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-2,s-6) := by
  have id : lane96_67∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_67 := by simp [room96,lane96_67];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_67.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_67];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_67,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_111 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-2,s-5) := by
  have id : lane104_247∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_247 := by simp [room96,lane104_247];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_247.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_247];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_247,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_112 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-2,s-4) := by
  have id : lane104_249∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_249 := by simp [room96,lane104_249];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_249.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_249];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_249,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_113 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-1,s-5) := by
  have id : lane104_226∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_226 := by simp [room96,lane104_226];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_226.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_226];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_226,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_114 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s-1,s-4) := by
  have id : lane104_334∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_334 := by simp [room96,lane104_334];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_334.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_334];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_334,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_115 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s,s-6) := by
  have id : lane104_916∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_916 := by simp [room96,lane104_916];omega
  have pay : 2*((s,s-6):P45).2+lane104_916.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_916];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_916,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_116 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+2,s-3) (s,s-4) := by
  have id : lane104_250∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_250 := by simp [room96,lane104_250];omega
  have pay : 2*((s,s-4):P45).2+lane104_250.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_250];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_250,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_117 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+3,s-5) (s-1,s-7) := by
  have id : lane96_190∈topBook96.toList := by decide
  have room : room96 n (s-1,s-7) lane96_190 := by simp [room96,lane96_190];omega
  have pay : 2*((s-1,s-7):P45).2+lane96_190.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_190];omega
  have got := topWin96 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_190,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_118 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+3,s-5) (s-1,s-6) := by
  have id : lane96_646∈topBook96.toList := by decide
  have room : room96 n (s-1,s-6) lane96_646 := by simp [room96,lane96_646];omega
  have pay : 2*((s-1,s-6):P45).2+lane96_646.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_646];omega
  have got := topWin96 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_646,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_119 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-2) (s+3,s-5) (s,s-7) := by
  have id : lane96_702∈topBook96.toList := by decide
  have room : room96 n (s,s-7) lane96_702 := by simp [room96,lane96_702];omega
  have pay : 2*((s,s-7):P45).2+lane96_702.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_702];omega
  have got := topWin96 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_702,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_119

end OMA.S_oeis_a225551.NearWestRecovery
