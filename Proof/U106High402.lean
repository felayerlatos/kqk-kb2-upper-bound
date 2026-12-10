import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_116 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-4,s) := by
  have id : lane104_115∈topBook104.toList := by decide
  have room : room96 n (s,s-4) lane104_115 := by simp [room96,lane104_115];omega
  have pay : 2*((s,s-4):P45).2+lane104_115.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_115];omega
  have got := topWin104 (z:=(s,s-4)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_115,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_117 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-4).toNat (s,s+1) (s-2,s-3) (s-3,s) := by
  have id : lane104_165∈topBook104.toList := by decide
  have room : room96 n (s,s-3) lane104_165 := by simp [room96,lane104_165];omega
  have pay : 2*((s,s-3):P45).2+lane104_165.g.p≤((2*s-4).toNat:ℤ) := by simp [lane104_165];omega
  have got := topWin104 (z:=(s,s-3)) (k:=(2*s-4).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_165,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms high106_117

end OMA.S_oeis_a225551.SolUpper106
