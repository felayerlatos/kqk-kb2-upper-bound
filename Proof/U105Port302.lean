import U102Bridge
import U104ZoneTop
import U105Port402
import U105Port403
import U105Port404
import U105Port405

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_227 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s,s) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (2,3)) (add45 (s-2,s-4) (2,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(2,3)) (q:=(2,4))
      (u:=(2,3)) (v:=(5,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (5,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_108 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_105 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_106 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_107 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_104 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_228 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s,s) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (2,2)) (add45 (s-2,s-3) (2,3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,2)) (q:=(2,3))
      (u:=(2,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_101 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_99 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_97 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_100 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_229 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s,s) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (1,3)) (add45 (s-1,s-4) (1,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(1,3)) (q:=(1,4))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_94 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_93 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_91 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_230 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s,s) (s,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-4) (0,3)) (add45 (s,s-4) (0,4)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(0,3)) (q:=(0,4))
      (u:=(0,3)) (v:=(-3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (-3,1)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_96 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_92 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_93 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_95 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_231 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s-1) (s,s) (s,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-3) (0,2)) (add45 (s,s-3) (0,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(0,2)) (q:=(0,3))
      (u:=(0,2)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_102 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_103 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_232 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s-2) (s-3,s-4) := by
  have id : lane96_429∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_429 := by simp [room96,lane96_429];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_429.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_429];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_429,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_233 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s-2) (s-3,s) := by
  have id : lane104_573∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_573 := by simp [room96,lane104_573];omega
  have pay : 2*((s,s-3):P45).2+lane104_573.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_573];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_573,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_234 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s-2) (s-1,s-4) := by
  have id : lane96_285∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_285 := by simp [room96,lane96_285];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_285.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_285];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_285,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_235 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s-2) (s-1,s-3) := by
  have id : lane96_427∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_427 := by simp [room96,lane96_427];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_427.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_427];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_427,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_236 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s) (s-3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-4) (3,4)) (add45 (s-3,s-4) (-1,4)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(3,4)) (q:=(-1,4))
      (u:=(3,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_116 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_118 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_117 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_237 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (3,2)) (add45 (s-3,s-2) (-1,2)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(3,2)) (q:=(-1,2))
      (u:=(2,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_55 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_56 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_238 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s) (s-2,s-4) := by
  have id : lane104_725∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_725 := by simp [room96,lane104_725];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_725.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_725];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_725,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_239 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-4,s) (s-2,s-3) := by
  have id : lane104_727∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_727 := by simp [room96,lane104_727];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_727.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_727];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_727,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_240 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s-2) (s-2,s-4) := by
  have id : lane96_367∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_367 := by simp [room96,lane96_367];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_367.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_367];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_367,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_241 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s-2) (s,s-4) := by
  have id : lane96_365∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_365 := by simp [room96,lane96_365];omega
  have pay : 2*((s,s-4):P45).2+lane96_365.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_365];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_365,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_242 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s-2) (s,s-3) := by
  have id : lane96_79∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_79 := by simp [room96,lane96_79];omega
  have pay : 2*((s,s-3):P45).2+lane96_79.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_79];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_79,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_243 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s-1) (s-2,s-4) := by
  have id : lane104_459∈topBook104.toList := by decide
  have room : room96 n (s-2,s-4) lane104_459 := by simp [room96,lane104_459];omega
  have pay : 2*((s-2,s-4):P45).2+lane104_459.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_459];omega
  have got := topWin104 (z:=(s-2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_459,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_244 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s-1) (s-1,s-4) := by
  have id : lane104_917∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_917 := by simp [room96,lane104_917];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_917.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_917];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_917,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_245 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s-1) (s-1,s-2) := by
  have id : lane104_251∈topBook104.toList := by decide
  have room : room96 n (s-1,s-2) lane104_251 := by simp [room96,lane104_251];omega
  have pay : 2*((s-1,s-2):P45).2+lane104_251.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_251];omega
  have got := topWin104 (z:=(s-1,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_251,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_246 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (2,4)) (add45 (s-2,s-4) (-1,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(2,4)) (q:=(-1,4))
      (u:=(2,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_122 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_124 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_123 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_247 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s) (s-2,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-2) (2,2)) (add45 (s-2,s-2) (-1,2)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(2,2)) (q:=(-1,2))
      (u:=(2,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_98 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_101 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_248 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (1,4)) (add45 (s-1,s-4) (-2,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(1,4)) (q:=(-2,4))
      (u:=(1,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_121 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_120 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_119 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_249 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-3,s) (s-1,s-3) := by
  have id : lane104_521∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_521 := by simp [room96,lane104_521];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_521.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_521];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_521,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_250 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s-1,s-4) (s+1,s-3) := by
  have id : lane96_198∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_198 := by simp [room96,lane96_198];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_198.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_198];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_198,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_250

end OMA.S_oeis_a225551.SolUpper105
