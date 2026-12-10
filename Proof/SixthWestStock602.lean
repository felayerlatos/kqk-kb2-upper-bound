import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_48 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-4,s-4) (s-2,s-5) := by
  have id : lane96_15∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_15 := by simp [room96,lane96_15];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_15.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_15];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_15,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_49 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s-2,s-7) := by
  have id : lane104_305∈topBook104.toList := by decide
  have room : room96 n (s-2,s-7) lane104_305 := by simp [room96,lane104_305];omega
  have pay : 2*((s-2,s-7):P45).2+lane104_305.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_305];omega
  have got := topWin104 (z:=(s-2,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_305,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_50 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s-2,s-6) := by
  have id : lane96_91∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_91 := by simp [room96,lane96_91];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_91.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_91];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_91,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_51 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s-1,s-7) := by
  have id : lane104_36∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_36 := by simp [room96,lane104_36];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_36.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_36];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_36,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_52 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s-1,s-5) := by
  have id : lane104_50∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_50 := by simp [room96,lane104_50];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_50.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_50];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_50,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_53 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s,s-6) := by
  have id : lane96_154∈topBook96.toList := by decide
  have room : room96 n (s,s-6) lane96_154 := by simp [room96,lane96_154];omega
  have pay : 2*((s,s-6):P45).2+lane96_154.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_154];omega
  have got := topWin96 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_154,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_54 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-3,s-4) (s,s-5) := by
  have id : lane96_380∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_380 := by simp [room96,lane96_380];omega
  have pay : 2*((s,s-5):P45).2+lane96_380.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_380];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_380,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_55 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-2,s-5) (s-5,s-4) := by
  have id : lane104_523∈topBook104.toList := by decide
  have room : room96 n (s-4,s-5) lane104_523 := by simp [room96,lane104_523];omega
  have pay : 2*((s-4,s-5):P45).2+lane104_523.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_523];omega
  have got := topWin104 (z:=(s-4,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_56 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s-2,s-5) (s-5,s-3) := by
  have id : lane104_521∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_521 := by simp [room96,lane104_521];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_521.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_521];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_521,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_57 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+1,s-4) (s-2,s-5) := by
  have id : lane104_244∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_244 := by simp [room96,lane104_244];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_244.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_244];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_244,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_58 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+1,s-4) (s-1,s-5) := by
  have id : lane104_238∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_238 := by simp [room96,lane104_238];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_238.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_238];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_238,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_59 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s-1,s-5) := by
  have id : lane104_104∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_104 := by simp [room96,lane104_104];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_104.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_104];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_104,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_60 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s-1,s-4) := by
  have id : lane104_240∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_240 := by simp [room96,lane104_240];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_240.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_240];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_240,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_61 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s,s-7) := by
  have id : lane104_144∈topBook104.toList := by decide
  have room : room96 n (s,s-7) lane104_144 := by simp [room96,lane104_144];omega
  have pay : 2*((s,s-7):P45).2+lane104_144.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_144];omega
  have got := topWin104 (z:=(s,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_144,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_62 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s,s-6) := by
  have id : lane104_162∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_162 := by simp [room96,lane104_162];omega
  have pay : 2*((s,s-6):P45).2+lane104_162.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_162];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_162,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_63 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s,s-4) := by
  have id : lane104_124∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_124 := by simp [room96,lane104_124];omega
  have pay : 2*((s,s-4):P45).2+lane104_124.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_124];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_124,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_64 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s+1,s-7) := by
  have id : lane104_438∈topBook104.toList := by decide
  have room : room96 n (s+1,s-7) lane104_438 := by simp [room96,lane104_438];omega
  have pay : 2*((s+1,s-7):P45).2+lane104_438.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_438];omega
  have got := topWin104 (z:=(s+1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_438,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_65 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s+1,s-6) := by
  have id : lane104_202∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_202 := by simp [room96,lane104_202];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_202.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_202];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_202,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_66 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-2) (s+2,s-3) (s+1,s-5) := by
  have id : lane104_254∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_254 := by simp [room96,lane104_254];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_254.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_254];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_254,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_67 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-1) (s+2,s-5) (s-1,s-7) := by
  have id : lane104_146∈topBook104.toList := by decide
  have room : room96 n (s-1,s-7) lane104_146 := by simp [room96,lane104_146];omega
  have pay : 2*((s-1,s-7):P45).2+lane104_146.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_146];omega
  have got := topWin104 (z:=(s-1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_146,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_68 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-1) (s+2,s-5) (s-1,s-6) := by
  have id : lane104_170∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_170 := by simp [room96,lane104_170];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_170.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_170];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_170,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_69 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-2,s-1) (s+2,s-5) (s+1,s-7) := by
  have id : lane104_722∈topBook104.toList := by decide
  have room : room96 n (s+1,s-7) lane104_722 := by simp [room96,lane104_722];omega
  have pay : 2*((s+1,s-7):P45).2+lane104_722.g.p≤((2*s-6).toNat:ℤ) := by simp [lane104_722];omega
  have got := topWin104 (z:=(s+1,s-7)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_722,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_70 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s-3,s-8) (s-2,s-6) := by
  have id : lane96_143∈topBook96.toList := by decide
  have room : room96 n (s-2,s-6) lane96_143 := by simp [room96,lane96_143];omega
  have pay : 2*((s-2,s-6):P45).2+lane96_143.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_143];omega
  have got := topWin96 (z:=(s-2,s-6)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_143,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_71 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-6).toNat (s-1,s-3) (s-3,s-8) (s-1,s-5) := by
  have id : lane96_73∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_73 := by simp [room96,lane96_73];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_73.g.p≤((2*s-6).toNat:ℤ) := by simp [lane96_73];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-6).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_73,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_71

end OMA.S_oeis_a225551.NearWestRecovery
