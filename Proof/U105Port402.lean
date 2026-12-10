import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_48 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-4) (s-1,s-6) := by
  have id : lane104_351∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_351 := by simp [room96,lane104_351];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_351.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_351];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_351,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_49 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-4) (s-1,s-5) := by
  have id : lane104_331∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_331 := by simp [room96,lane104_331];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_331.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_331];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_331,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_50 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-4) (s,s-6) := by
  have id : lane104_214∈topBook104.toList := by decide
  have room : room96 n (s,s-6) lane104_214 := by simp [room96,lane104_214];omega
  have pay : 2*((s,s-6):P45).2+lane104_214.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_214];omega
  have got := topWin104 (z:=(s,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_214,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_51 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-4) (s,s-5) := by
  have id : lane104_318∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_318 := by simp [room96,lane104_318];omega
  have pay : 2*((s,s-5):P45).2+lane104_318.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_318];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_318,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_52 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-3) (s-3,s-5) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-3,s-5) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-3,s-5):P45).2+lane96_367.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-3,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_53 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-3) (s-1,s-5) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_365.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_54 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s-3) (s-1,s-4) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_79.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_55 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s) (s-3,s-3) := by
  have id : lane104_519∈topBook104.toList := by decide
  have room : room96 n (s-3,s-3) lane104_519 := by simp [room96,lane104_519];omega
  have pay : 2*((s-3,s-3):P45).2+lane104_519.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_519];omega
  have got := topWin104 (z:=(s-3,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_519,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_56 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-4,s) (s-2,s-3) := by
  have id : lane104_517∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_517 := by simp [room96,lane104_517];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_517.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_517];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_517,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_57 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-6) (s-2,s-4) := by
  have id : lane96_445∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_445 := by simp [room96,lane96_445];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_445.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_445];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_445,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_58 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-6) (s-2,s-3) := by
  have id : lane96_299∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_299 := by simp [room96,lane96_299];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_299.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_299];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_299,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_59 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-6) (s-1,s-5) := by
  have id : lane96_351∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_351 := by simp [room96,lane96_351];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_351.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_351];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_351,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_60 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-6) (s-1,s-3) := by
  have id : lane96_73∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_73 := by simp [room96,lane96_73];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_73.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_73];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_73,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_61 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s-2,s-6) := by
  have id : lane104_913∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_913 := by simp [room96,lane104_913];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_913.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_913];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_913,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_62 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s-2,s-5) := by
  have id : lane96_449∈topBook96.toList := by decide
  have room : room96 n (s-2,s-5) lane96_449 := by simp [room96,lane96_449];omega
  have pay : 2*((s-2,s-5):P45).2+lane96_449.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_449];omega
  have got := topWin96 (z:=(s-2,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_449,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_63 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s-1,s-6) := by
  have id : lane104_445∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_445 := by simp [room96,lane104_445];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_445.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_445];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_445,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_64 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s-1,s-4) := by
  have id : lane96_15∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_15 := by simp [room96,lane96_15];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_15.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_15];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_15,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_65 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s,s-5) := by
  have id : lane96_42∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_42 := by simp [room96,lane96_42];omega
  have pay : 2*((s,s-5):P45).2+lane96_42.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_42];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_42,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_66 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s,s-4) := by
  have id : lane96_74∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_74 := by simp [room96,lane96_74];omega
  have pay : 2*((s,s-4):P45).2+lane96_74.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_74];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_74,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_67 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s+1,s-6) := by
  have id : lane104_352∈topBook104.toList := by decide
  have room : room96 n (s+1,s-6) lane104_352 := by simp [room96,lane104_352];omega
  have pay : 2*((s+1,s-6):P45).2+lane104_352.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_352];omega
  have got := topWin104 (z:=(s+1,s-6)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_352,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_68 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s+1,s-5) := by
  have id : lane96_62∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_62 := by simp [room96,lane96_62];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_62.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_62];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_62,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_69 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s-3,s-3) (s+1,s-4) := by
  have id : lane96_102∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_102 := by simp [room96,lane96_102];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_102.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_102];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_102,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_70 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s-1) (s+1,s-5) (s-1,s-4) := by
  have id : lane104_582∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_582 := by simp [room96,lane104_582];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_582.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_582];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_582,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_71 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-4,s-2) (s-3,s-4) := by
  have id : lane104_267∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_267 := by simp [room96,lane104_267];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_267.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_267];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_267,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_71

end OMA.S_oeis_a225551.SolUpper105
