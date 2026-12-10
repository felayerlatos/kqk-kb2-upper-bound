import U102Bridge
import U104ZoneTop
import U106High501

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_92 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-5) (s-4,s-4) := by
  have id : lane96_533∈topBook96.toList := by decide
  have room : room96 n (s-4,s-4) lane96_533 := by simp [room96,lane96_533];omega
  have pay : 2*((s-4,s-4):P45).2+lane96_533.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_533];omega
  have got := topWin96 (z:=(s-4,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_533,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_93 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-5) (s-4,s-2) := by
  have id : lane96_133∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_133 := by simp [room96,lane96_133];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_133.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_133];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_133,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_94 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s) (s-2,s-5) (s-3,s-2) := by
  have id : lane96_531∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_531 := by simp [room96,lane96_531];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_531.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_531];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_531,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_95 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-3,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_239.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_96 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-3,s) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s,s-3):P45).2+lane96_205.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_97 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s-1,s+1) (s-1,s-4) (s-2,s-2) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-2,s-2) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-2,s-2):P45).2+lane96_241.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-2,s-2)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_98 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s-1,s-5) := by
  have id : lane96_119∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_119 := by simp [room96,lane96_119];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_119.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_119];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_119,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_99 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s,s-5) := by
  have id : lane96_732∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_732 := by simp [room96,lane96_732];omega
  have pay : 2*((s,s-5):P45).2+lane96_732.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_732];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_732,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_100 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s+1,s-5) := by
  have id : lane96_734∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_734 := by simp [room96,lane96_734];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_734.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_734];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_734,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_101 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s+1,s-4) := by
  have id : lane96_738∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_738 := by simp [room96,lane96_738];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_738.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_738];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_738,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_102 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-2) (s+3,s) (s+2,s-3) := by
  have id : lane96_236∈topBook96.toList := by decide
  have room : room96 n (s+2,s-3) lane96_236 := by simp [room96,lane96_236];omega
  have pay : 2*((s+2,s-3):P45).2+lane96_236.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_236];omega
  have got := topWin96 (z:=(s+2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_236,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_103 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-2) (s-2,s-4) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-4) (2,3)) (add45 (s-2,s-4) (3,2)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(2,3)) (q:=(3,2))
      (u:=(2,3)) (v:=(4,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (4,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_67 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_64 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_65 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_66 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_63 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_104 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-2) (s-2,s-3) := by
  have sw : Win n ((2*s-4-1).toNat+1) (add45 (s-2,s-3) (2,2)) (add45 (s-2,s-3) (3,1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,2)) (q:=(3,1))
      (u:=(2,2)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_55 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_54 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_53 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_105 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+1,s-2) (s,s-4) := by
  have id : lane104_52∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_52 := by simp [room96,lane104_52];omega
  have pay : 2*((s,s-4):P45).2+lane104_52.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_52];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_52,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_106 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-2,s-4) := by
  have id : lane96_107∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_107 := by simp [room96,lane96_107];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_107.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_107];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_107,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_107 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-2,s-3) := by
  have id : lane104_847∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_847 := by simp [room96,lane104_847];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_847.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_847];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_847,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_108 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-1,s-5) := by
  have id : lane96_67∈topBook96.toList := by decide
  have room : room96 n (s-1,s-5) lane96_67 := by simp [room96,lane96_67];omega
  have pay : 2*((s-1,s-5):P45).2+lane96_67.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_67];omega
  have got := topWin96 (z:=(s-1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_67,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_109 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-1,s-4) := by
  have id : lane104_247∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_247 := by simp [room96,lane104_247];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_247.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_247];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_247,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_110 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s-1,s-3) := by
  have id : lane104_249∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_249 := by simp [room96,lane104_249];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_249.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_249];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_249,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_111 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s,s-4) := by
  have id : lane104_226∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_226 := by simp [room96,lane104_226];omega
  have pay : 2*((s,s-4):P45).2+lane104_226.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_226];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_226,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_112 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s,s-3) := by
  have id : lane104_334∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_334 := by simp [room96,lane104_334];omega
  have pay : 2*((s,s-3):P45).2+lane104_334.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_334];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_334,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_113 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s+1,s-5) := by
  have id : lane104_916∈topBook104.toList := by decide
  have room : room96 n (s+1,s-5) lane104_916 := by simp [room96,lane104_916];omega
  have pay : 2*((s+1,s-5):P45).2+lane104_916.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_916];omega
  have got := topWin104 (z:=(s+1,s-5)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_916,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_114 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s-1) (s+3,s-2) (s+1,s-3) := by
  have id : lane104_250∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_250 := by simp [room96,lane104_250];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_250.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_250];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_250,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_115 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-4,s-2) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_429.g.p≤((2*s-4).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms high106_115

end OMA.S_oeis_a225551.SolUpper106
