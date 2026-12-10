import U102Bridge
import U104ZoneTop
import U106High200

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_178 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s-2,s-5) (s-4,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-4,s-2) (0,3)) (add45 (s-4,s-2) (2,-3)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(0,3)) (q:=(2,-3))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_147 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_146 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_145 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_179 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s-2,s-5) (s-4,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-4,s-1) (0,2)) (add45 (s-4,s-1) (2,-4)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(0,2)) (q:=(2,-4))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert high106_149 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_180 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s-2,s-5) (s-3,s-3) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-3) (-1,4)) (add45 (s-3,s-3) (1,-2)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(-1,4)) (q:=(1,-2))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_152 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_151 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_150 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_181 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s-2,s-5) (s-3,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-1) (-1,2)) (add45 (s-3,s-1) (1,-4)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(-1,2)) (q:=(1,-4))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert high106_148 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_182 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-2,s-5) (s-4,s-2) := by
  have id : lane96_841∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_841 := by simp [room96,lane96_841];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_841.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_841];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_841,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_183 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-2,s-5) (s-4,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-4,s-1) (1,2)) (add45 (s-4,s-1) (2,-4)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(1,2)) (q:=(2,-4))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_155 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_156 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_184 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-2,s-5) (s-3,s-3) := by
  have id : lane96_825∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_825 := by simp [room96,lane96_825];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_825.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_825];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_825,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_185 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-2,s-5) (s-3,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (1,-4)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(1,-4))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert high106_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_186 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-1,s-4) (s-3,s-3) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-3) (0,4)) (add45 (s-3,s-3) (2,-1)) (s-3,s-3) := by
    refine stepBridge102 (z:=(s-3,s-3)) (w:=(0,4)) (q:=(2,-1))
      (u:=(1,4)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_158 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_162 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_159 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_187 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-1,s-4) (s-3,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-1) (0,2)) (add45 (s-3,s-1) (2,-3)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,2)) (q:=(2,-3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert high106_154 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_188 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-1,s-4) (s-2,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-2,s-2) (-1,3)) (add45 (s-2,s-2) (1,-2)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(-1,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert high106_153 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_189 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s-1,s-4) (s-2,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-2,s-1) (-1,2)) (add45 (s-2,s-1) (1,-3)) (s-2,s-1) := by
    refine stepBridge102 (z:=(s-2,s-1)) (w:=(-1,2)) (q:=(1,-3))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert high106_157 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_190 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-2,s) (s-4,s-3) := by
  have id : lane96_609∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_609 := by simp [room96,lane96_609];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_609.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_609];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_609,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_191 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-2,s) (s-4,s-1) := by
  have id : lane96_255∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_255 := by simp [room96,lane96_255];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_255.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_255];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_255,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_192 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-2,s) (s-3,s-3) := by
  have id : lane96_611∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_611 := by simp [room96,lane96_611];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_611.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_611];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_611,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_193 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-1,s-4) (s-3,s-3) := by
  have id : lane96_547∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_547 := by simp [room96,lane96_547];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_547.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_547];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_547,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_194 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-1,s-4) (s-3,s-1) := by
  have id : lane96_537∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_537 := by simp [room96,lane96_537];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_537.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_537];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_537,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_195 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-1,s-4) (s-2,s-1) := by
  have id : lane96_543∈topBook96.toList := by decide
  have room : room96 n (s-1,s-2) lane96_543 := by simp [room96,lane96_543];omega
  have pay : 2*((s-1,s-2):P45).2+lane96_543.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_543];omega
  have got := topWin96 (z:=(s-1,s-2)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_543,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_196 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-1,s+4) (s-3,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-2) (1,3)) (add45 (s-3,s-2) (2,6)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(1,3)) (q:=(2,6))
      (u:=(1,3)) (v:=(2,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (2,-2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_162 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_159 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_161 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_160 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_163 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_158 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_197 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-1,s+4) (s-3,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-3,s-1) (1,2)) (add45 (s-3,s-1) (2,5)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(1,2)) (q:=(2,5))
      (u:=(1,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_164 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_165 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_198 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s-1,s+4) (s-2,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-2,s-2) (0,3)) (add45 (s-2,s-2) (1,6)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(0,3)) (q:=(1,6))
      (u:=(0,3)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_163 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_161 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_160 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_199 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s-1,s-4) (s-3,s-1) := by
  have id : lane96_239∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_239 := by simp [room96,lane96_239];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_239.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_239];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_239,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_200 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s-1,s-4) (s-3,s) := by
  have id : lane96_205∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_205 := by simp [room96,lane96_205];omega
  have pay : 2*((s,s-3):P45).2+lane96_205.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_205];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_205,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_201 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s-1,s-4) (s-2,s-2) := by
  have id : lane96_241∈topBook96.toList := by decide
  have room : room96 n (s-2,s-2) lane96_241 := by simp [room96,lane96_241];omega
  have pay : 2*((s-2,s-2):P45).2+lane96_241.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_241];omega
  have got := topWin96 (z:=(s-2,s-2)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_241,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms high106_201

end OMA.S_oeis_a225551.SolUpper106
