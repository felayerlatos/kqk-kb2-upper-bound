import U102Bridge
import U104ZoneTop
import U105Port300
import U105Port302
import U105Port303

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_325 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s-1,s) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (2,3)) (add45 (s-2,s-3) (1,3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,3)) (q:=(1,3))
      (u:=(2,3)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_249 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_247 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_246 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_248 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_326 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s-1,s) (s,s-3) := by
  have id : lane96_35∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_35 := by simp [room96,lane96_35];omega
  have pay : 2*((s,s-3):P45).2+lane96_35.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_35];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_35,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_327 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s-1,s) (s+1,s-3) := by
  have id : lane96_54∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_54 := by simp [room96,lane96_54];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_54.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_54];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_54,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_328 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+1,s) (s-1,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-3) (1,3)) (add45 (s-1,s-3) (2,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,3)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_194 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_191 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_193 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_190 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_329 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+1,s) (s,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-3) (0,3)) (add45 (s,s-3) (1,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(0,3)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_192 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_193 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_191 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_330 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+2,s-1) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (2,3)) (add45 (s-2,s-3) (4,2)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,3)) (q:=(4,2))
      (u:=(2,3)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_243 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_245 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_244 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_331 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+2,s-1) (s-2,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-2) (2,2)) (add45 (s-2,s-2) (4,1)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(2,2)) (q:=(4,1))
      (u:=(2,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_251 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_252 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_332 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+2,s-1) (s-1,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-3) (1,3)) (add45 (s-1,s-3) (3,2)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,3)) (q:=(3,2))
      (u:=(0,2)) (v:=(3,2)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (3,2)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_196 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_197 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_195 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_333 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+2,s-1) (s,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-2) (0,2)) (add45 (s,s-2) (2,1)) (s,s-2) := by
    refine stepBridge102 (z:=(s,s-2)) (w:=(0,2)) (q:=(2,1))
      (u:=(0,2)) (v:=(-1,-2)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-1,-2)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_250 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_334 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+3,s-2) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (2,3)) (add45 (s-2,s-3) (5,1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,3)) (q:=(5,1))
      (u:=(2,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_235 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_234 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_232 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_335 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+3,s-2) (s-2,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-1) (2,1)) (add45 (s-2,s-1) (5,-1)) (s-2,s-1) := by
    refine stepBridge102 (z:=(s-2,s-1)) (w:=(2,1)) (q:=(5,-1))
      (u:=(2,1)) (v:=(-2,-1)) (f₀:=(-1,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-2,-1)=[(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_233 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_336 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+3,s-2) (s-1,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-3) (1,3)) (add45 (s-1,s-3) (4,1)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(1,3)) (q:=(4,1))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_242 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_241 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_240 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_337 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s) (s+3,s-2) (s,s-3) := by
  have id : lane104_244∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_244 := by simp [room96,lane104_244];omega
  have pay : 2*((s,s-3):P45).2+lane104_244.g.p≤((2*s-2).toNat:ℤ) := by simp [lane104_244];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_244,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_338 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s+1) (s-3,s-1) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (2,4)) (add45 (s-2,s-3) (-1,2)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(2,4)) (q:=(-1,2))
      (u:=(2,3)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_243 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_245 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_244 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_339 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s+1) (s-3,s-1) (s,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-3) (0,4)) (add45 (s,s-3) (-3,2)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(0,4)) (q:=(-3,2))
      (u:=(1,3)) (v:=(-3,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-3,2)=[(1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_265 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_263 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_266 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_264 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_261 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_260 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_340 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s+1) (s-3,s-1) (s,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-2) (0,3)) (add45 (s,s-2) (-3,1)) (s,s-2) := by
    refine stepBridge102 (z:=(s,s-2)) (w:=(0,3)) (q:=(-3,1))
      (u:=(1,2)) (v:=(-3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-3,1)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_266 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_261 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_262 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_265 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_341 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s+1) (s,s-2) (s-3,s-1) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_211.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_342 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s,s+1) (s,s-2) (s-3,s) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-3):P45).2+lane96_115.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_343 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s-1) (s+3,s) (s,s-4) := by
  have id : lane96_61∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_61 := by simp [room96,lane96_61];omega
  have pay : 2*((s,s-4):P45).2+lane96_61.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_61];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_61,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_344 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s-1) (s+3,s) (s+1,s-4) := by
  have id : lane96_30∈topBook96.toList := by decide
  have room : room96 n (s+1,s-4) lane96_30 := by simp [room96,lane96_30];omega
  have pay : 2*((s+1,s-4):P45).2+lane96_30.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_30];omega
  have got := topWin96 (z:=(s+1,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_30,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_345 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s-1) (s+3,s) (s+1,s-3) := by
  have id : lane96_36∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_36 := by simp [room96,lane96_36];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_36.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_36];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_36,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_346 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s-1) (s+3,s) (s+2,s-4) := by
  have id : lane96_38∈topBook96.toList := by decide
  have room : room96 n (s+2,s-4) lane96_38 := by simp [room96,lane96_38];omega
  have pay : 2*((s+2,s-4):P45).2+lane96_38.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_38];omega
  have got := topWin96 (z:=(s+2,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_38,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_347 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s-1) (s+3,s) (s+2,s-3) := by
  have id : lane96_56∈topBook96.toList := by decide
  have room : room96 n (s+2,s-3) lane96_56 := by simp [room96,lane96_56];omega
  have pay : 2*((s+2,s-3):P45).2+lane96_56.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_56];omega
  have got := topWin96 (z:=(s+2,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_56,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_348 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s+1,s) (s,s) (s-2,s-4) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-4) (3,4)) (add45 (s-2,s-4) (2,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(3,4)) (q:=(2,4))
      (u:=(3,4)) (v:=(-2,0)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,4) (-2,0)=[(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_254 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_253 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_256 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_255 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms port105_348

end OMA.S_oeis_a225551.SolUpper105
