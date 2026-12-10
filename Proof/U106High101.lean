import U102Bridge
import U104ZoneTop
import U106High200
import U106High201

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_202 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s-1,s) (s-3,s-3) := by
  have id : lane96_609∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_609 := by simp [room96,lane96_609];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_609.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_609];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_609,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_203 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s-1,s) (s-3,s-1) := by
  have id : lane96_255∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_255 := by simp [room96,lane96_255];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_255.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_255];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_255,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_204 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s-1,s) (s-2,s-3) := by
  have id : lane96_611∈topBook96.toList := by decide
  have room : room96 n (s-3,s-2) lane96_611 := by simp [room96,lane96_611];omega
  have pay : 2*((s-3,s-2):P45).2+lane96_611.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_611];omega
  have got := topWin96 (z:=(s-3,s-2)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_611,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_205 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s-1,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-1,s-2) (1,3)) (add45 (s-1,s-2) (4,2)) (s-1,s-2) := by
    refine stepBridge102 (z:=(s-1,s-2)) (w:=(1,3)) (q:=(4,2))
      (u:=(1,3)) (v:=(2,0)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (2,0)=[(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_177 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_176 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_175 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_174 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_206 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s-1,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s-1,s-1) (1,2)) (add45 (s-1,s-1) (4,1)) (s-1,s-1) := by
    refine stepBridge102 (z:=(s-1,s-1)) (w:=(1,2)) (q:=(4,1))
      (u:=(1,2)) (v:=(0,1)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (0,1)=[(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_173 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_172 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_207 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s,s-2) (0,3)) (add45 (s,s-2) (3,2)) (s,s-2) := by
    refine stepBridge102 (z:=(s,s-2)) (w:=(0,3)) (q:=(3,2))
      (u:=(-1,2)) (v:=(3,2)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (3,2)=[(-1,0),(1,1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_167 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_170 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_169 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_166 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_208 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s+1,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s+1,s-1) (-1,2)) (add45 (s+1,s-1) (2,1)) (s+1,s-1) := by
    refine stepBridge102 (z:=(s+1,s-1)) (w:=(-1,2)) (q:=(2,1))
      (u:=(-2,1)) (v:=(2,1)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,1) (2,1)=[(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_171 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_168 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms high106_208

end OMA.S_oeis_a225551.SolUpper106
