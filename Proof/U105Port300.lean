import U102Bridge
import U104ZoneTop
import U105Port400
import U105Port401
import U105Port402
import U105Port403

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_179 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-2) (s+3,s) (s-3,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-5) (1,3)) (add45 (s-3,s-5) (6,5)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(1,3)) (q:=(6,5))
      (u:=(1,3)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_1 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_3 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_2 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_180 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-2) (s+3,s) (s-3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-4) (1,2)) (add45 (s-3,s-4) (6,4)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,2)) (q:=(6,4))
      (u:=(1,2)) (v:=(-1,-3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,-3)=[(1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_3 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_0 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_181 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-2) (s+3,s) (s-1,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-5) (-1,3)) (add45 (s-1,s-5) (4,5)) (s-1,s-5) := by
    refine stepBridge102 (z:=(s-1,s-5)) (w:=(-1,3)) (q:=(4,5))
      (u:=(0,2)) (v:=(4,5)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (4,5)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_11 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_9 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_10 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_8 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_182 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s-3,s-6) (s-4,s-4) := by
  have id : lane96_597∈topBook96.toList := by decide
  have room : room96 n (s-4,s-4) lane96_597 := by simp [room96,lane96_597];omega
  have pay : 2*((s-4,s-4):P45).2+lane96_597.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_597];omega
  have got := topWin96 (z:=(s-4,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_597,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_183 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s-3,s-6) (s-4,s-3) := by
  have id : lane96_531∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_531 := by simp [room96,lane96_531];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_531.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_531];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_531,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_184 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s-3,s-6) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (0,3)) (add45 (s-2,s-4) (-1,-2)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(0,3)) (q:=(-1,-2))
      (u:=(0,2)) (v:=(-1,-2)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-1,-2)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_4 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_185 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s-3,s-6) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (0,2)) (add45 (s-2,s-3) (-1,-3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(0,2)) (q:=(-1,-3))
      (u:=(1,2)) (v:=(-1,-3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,-3)=[(1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_60 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_57 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_186 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s-2,s-5) (s-4,s-4) := by
  have id : lane96_131∈topBook96.toList := by decide
  have room : room96 n (s-4,s-4) lane96_131 := by simp [room96,lane96_131];omega
  have pay : 2*((s-4,s-4):P45).2+lane96_131.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_131];omega
  have got := topWin96 (z:=(s-4,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_131,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_187 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-2,s-1) (s-2,s-5) (s-4,s-2) := by
  have id : lane96_125∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_125 := by simp [room96,lane96_125];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_125.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_125];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_125,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_188 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s-1,s) (s-4,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-2) (3,1)) (add45 (s-4,s-2) (3,2)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(3,1)) (q:=(3,2))
      (u:=(3,1)) (v:=(-2,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,1) (-2,-3)=[(-1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_20 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_22 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_24 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_23 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_21 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_19 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_189 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s-1,s) (s-4,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-4,s-1) (3,0)) (add45 (s-4,s-1) (3,1)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(3,0)) (q:=(3,1))
      (u:=(3,0)) (v:=(-3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (3,0) (-3,1)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_18 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_15 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_16 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_17 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_190 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+1,s) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (3,4)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(3,4))
      (u:=(1,3)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-3,-2)=[(1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_29 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_27 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_30 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_28 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_26 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_25 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_191 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+1,s) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (0,3)) (add45 (s-1,s-4) (2,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,3)) (q:=(2,4))
      (u:=(0,3)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_44 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_41 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_43 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_45 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_192 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+1,s) (s-1,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-3) (0,2)) (add45 (s-1,s-3) (2,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,2)) (q:=(2,3))
      (u:=(0,2)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-3,-2)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_45 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_42 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_44 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_41 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_193 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+1,s) (s,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-4) (-1,3)) (add45 (s,s-4) (1,4)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(-1,3)) (q:=(1,4))
      (u:=(-1,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_13 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_14 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_12 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_194 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+1,s) (s,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-3) (-1,2)) (add45 (s,s-3) (1,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,2)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_70 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_195 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+2,s-1) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (4,3)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(4,3))
      (u:=(1,3)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_58 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_60 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_59 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_196 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+2,s-1) (s-2,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-3) (1,2)) (add45 (s-2,s-3) (4,2)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(1,2)) (q:=(4,2))
      (u:=(1,2)) (v:=(-1,-3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-1,-3)=[(1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_60 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_57 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_197 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+2,s-1) (s,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s,s-4) (-1,3)) (add45 (s,s-4) (2,3)) (s,s-4) := by
    refine stepBridge102 (z:=(s,s-4)) (w:=(-1,3)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_81 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_78 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_80 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_77 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_198 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+2,s-1) (s+1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+1,s-4) (-2,3)) (add45 (s+1,s-4) (1,3)) (s+1,s-4) := by
    refine stepBridge102 (z:=(s+1,s-4)) (w:=(-2,3)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_79 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_80 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_78 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_199 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+3,s-3) (s-3,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-4) (2,3)) (add45 (s-3,s-4) (6,1)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(2,3)) (q:=(6,1))
      (u:=(2,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_40 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_39 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_37 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_200 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+3,s-3) (s-3,s-2) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-3,s-2) (2,1)) (add45 (s-3,s-2) (6,-1)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(2,1)) (q:=(6,-1))
      (u:=(2,1)) (v:=(-2,-1)) (f₀:=(-1,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-2,-1)=[(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_38 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_201 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+3,s-3) (s-2,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (5,1)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(5,1))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_54 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_53 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_52 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_202 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s-1,s-1) (s+3,s-3) (s-1,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-1,s-4) (0,3)) (add45 (s-1,s-4) (4,1)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,3)) (q:=(4,1))
      (u:=(0,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_66 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_65 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_62 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms port105_202

end OMA.S_oeis_a225551.SolUpper105
