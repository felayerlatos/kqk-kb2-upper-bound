import U102Bridge
import U104ZoneTop
import U105Port403
import U105Port404
import U105Port405

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_251 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s,s-3) (s-3,s-2) := by
  have id : lane104_523∈topBook104.toList := by decide
  have room : room96 n (s-2,s-3) lane104_523 := by simp [room96,lane104_523];omega
  have pay : 2*((s-2,s-3):P45).2+lane104_523.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_523];omega
  have got := topWin104 (z:=(s-2,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_252 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s) (s,s-3) (s-3,s-1) := by
  have id : lane104_521∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_521 := by simp [room96,lane104_521];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_521.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_521];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_521,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_253 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-4,s-4) (s-2,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-5) (3,5)) (add45 (s-2,s-5) (-2,1)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(3,5)) (q:=(-2,1))
      (u:=(2,4)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_89 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_88 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_86 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_254 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-4,s-4) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (3,3)) (add45 (s-2,s-3) (-2,-1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(3,3)) (q:=(-2,-1))
      (u:=(3,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_130 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_129 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_128 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_255 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-4,s-4) (s-1,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-5) (2,5)) (add45 (s-1,s-5) (-3,1)) (s-1,s-5) := by
    refine stepBridge102 (z:=(s-1,s-5)) (w:=(2,5)) (q:=(-3,1))
      (u:=(2,5)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,5) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_133 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_132 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_131 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_256 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-4,s-4) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (2,3)) (add45 (s-1,s-3) (-3,-1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(2,3)) (q:=(-3,-1))
      (u:=(1,2)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-3,-1)=[(1,0),(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_90 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_87 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_257 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-3) (s-2,s-5) := by
  have id : lane104_697∈topBook104.toList := by decide
  have room : room96 n (s-2,s-5) lane104_697 := by simp [room96,lane104_697];omega
  have pay : 2*((s-2,s-5):P45).2+lane104_697.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_697];omega
  have got := topWin104 (z:=(s-2,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_697,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_258 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-3) (s,s-5) := by
  have id : lane104_475∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_475 := by simp [room96,lane104_475];omega
  have pay : 2*((s,s-5):P45).2+lane104_475.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_475];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_475,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_259 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-3) (s,s-4) := by
  have id : lane104_705∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_705 := by simp [room96,lane104_705];omega
  have pay : 2*((s,s-4):P45).2+lane104_705.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_705];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_705,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_260 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s-1,s-4) := by
  have id : lane96_183∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_183 := by simp [room96,lane96_183];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_183.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_183];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_183,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_261 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s-1,s-2) := by
  have id : lane96_123∈topBook96.toList := by decide
  have room : room96 n (s-1,s-2) lane96_123 := by simp [room96,lane96_123];omega
  have pay : 2*((s-1,s-2):P45).2+lane96_123.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_123];omega
  have got := topWin96 (z:=(s-1,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_123,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_262 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s,s-3) := by
  have id : lane96_85∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_85 := by simp [room96,lane96_85];omega
  have pay : 2*((s,s-3):P45).2+lane96_85.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_85];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_85,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_263 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s,s-2) := by
  have id : lane104_121∈topBook104.toList := by decide
  have room : room96 n (s,s-2) lane104_121 := by simp [room96,lane104_121];omega
  have pay : 2*((s,s-2):P45).2+lane104_121.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_121];omega
  have got := topWin104 (z:=(s,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_121,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_264 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s+1,s-4) := by
  have id : lane104_63∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_63 := by simp [room96,lane104_63];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_63.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_63];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_63,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_265 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s+1,s-3) := by
  have id : lane104_117∈topBook104.toList := by decide
  have room : room96 n (s+1,s-3) lane104_117 := by simp [room96,lane104_117];omega
  have pay : 2*((s+1,s-3):P45).2+lane104_117.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_117];omega
  have got := topWin104 (z:=(s+1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_117,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_266 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s-1) (s+1,s-2) := by
  have id : lane104_119∈topBook104.toList := by decide
  have room : room96 n (s+1,s-2) lane104_119 := by simp [room96,lane104_119];omega
  have pay : 2*((s+1,s-2):P45).2+lane104_119.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_119];omega
  have got := topWin104 (z:=(s+1,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_119,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_267 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (3,4)) (add45 (s-2,s-4) (-1,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(3,4)) (q:=(-1,4))
      (u:=(3,4)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,4) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_134 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_136 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_135 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_268 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s) (s-2,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-2) (3,2)) (add45 (s-2,s-2) (-1,2)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(3,2)) (q:=(-1,2))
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

theorem port105_269 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s) (s-1,s-4) := by
  have id : lane104_725∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_725 := by simp [room96,lane104_725];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_725.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_725];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_725,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_270 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-3,s) (s-1,s-3) := by
  have id : lane104_727∈topBook104.toList := by decide
  have room : room96 n (s-1,s-3) lane104_727 := by simp [room96,lane104_727];omega
  have pay : 2*((s-1,s-3):P45).2+lane104_727.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_727];omega
  have got := topWin104 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_727,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_271 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-2,s) (s-1,s-3) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_211.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_272 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s-2,s) (s,s-3) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-3):P45).2+lane96_115.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_273 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s-1,s-2) := by
  have id : lane96_545∈topBook96.toList := by decide
  have room : room96 n (s-1,s-2) lane96_545 := by simp [room96,lane96_545];omega
  have pay : 2*((s-1,s-2):P45).2+lane96_545.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_545];omega
  have got := topWin96 (z:=(s-1,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_545,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_274 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+2,s-1) (s-2,s) (s+1,s-4) := by
  have id : lane104_969∈topBook104.toList := by decide
  have room : room96 n (s+1,s-4) lane104_969 := by simp [room96,lane104_969];omega
  have pay : 2*((s+1,s-4):P45).2+lane104_969.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_969];omega
  have got := topWin104 (z:=(s+1,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_969,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms port105_274

end OMA.S_oeis_a225551.SolUpper105
