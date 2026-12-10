import RightExtraStock100

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockHub_0 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+4,s) (s-1,s-1) :=
  rightExtraStockStep_255 size board

#print axioms rightExtraStockHub_0
theorem rightExtraStockHub_1 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+4,s) (s-2,s-1) :=
  rightExtraStockStep_254 size board

#print axioms rightExtraStockHub_1

end OMA.S_oeis_a225551.NearWestRecovery
