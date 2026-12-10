import U102Bridge
import U104ZoneTop
import U106High401

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_142 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s+1) (s-1,s-4) (s-2,s-1) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s-2,s-1) (2,2)) (add45 (s-2,s-1) (1,-3)) (s-2,s-1) := by
    refine stepBridge102 (z:=(s-2,s-1)) (w:=(2,2)) (q:=(1,-3))
      (u:=(1,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-3)=[(-1,0),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_95 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_97 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_96 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_143 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s+1) (s,s-2) (s-3,s-1) := by
  have id : lane96_211∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_211 := by simp [room96,lane96_211];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_211.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_211];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_211,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_144 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s,s+1) (s,s-2) (s-3,s) := by
  have id : lane96_115∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_115 := by simp [room96,lane96_115];omega
  have pay : 2*((s,s-3):P45).2+lane96_115.g.p≤((2*s-3).toNat:ℤ) := by simp [lane96_115];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms high106_144

end OMA.S_oeis_a225551.SolUpper106
