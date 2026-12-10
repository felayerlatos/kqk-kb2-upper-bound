import U102Bridge
import U104ZoneTop
import U105Port407

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_299 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s) (s+1,s-3) (s+4,s-2) := by
  have id : lane104_529∈topBook104.toList := by decide
  have room : room96 n (s-2,s-2) lane104_529 := by simp [room96,lane104_529];omega
  have pay : 2*((s-2,s-2):P45).2+lane104_529.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_529];omega
  have got := topWin104 (z:=(s-2,s-2)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert DeepArrival.FileMirror.rotateWin (swapWin got) using 1 <;>
    (try simp [add45,lane104_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_300 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+3,s) (s+2,s-4) (s+4,s-3) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-3) (-1,3)) (add45 (s+4,s-3) (-2,-1)) (s+4,s-3) := by
    refine stepBridge102 (z:=(s+4,s-3)) (w:=(-1,3)) (q:=(-2,-1))
      (u:=(0,2)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-2,-1)=[(1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_178 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms port105_300

end OMA.S_oeis_a225551.SolUpper105
