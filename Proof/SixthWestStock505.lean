import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_287 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s+1,s-3) (s+5,s) (s+2,s-6) := by
  have id : lane104_422∈topBook104.toList := by decide
  have room : room96 n (s+2,s-6) lane104_422 := by simp [room96,lane104_422];omega
  have pay : 2*((s+2,s-6):P45).2+lane104_422.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_422];omega
  have got := topWin104 (z:=(s+2,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_422,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_288 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s+1,s-3) (s+5,s) (s+2,s-5) := by
  have id : lane104_424∈topBook104.toList := by decide
  have room : room96 n (s+2,s-5) lane104_424 := by simp [room96,lane104_424];omega
  have pay : 2*((s+2,s-5):P45).2+lane104_424.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_424];omega
  have got := topWin104 (z:=(s+2,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_424,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_288

end OMA.S_oeis_a225551.NearWestRecovery
