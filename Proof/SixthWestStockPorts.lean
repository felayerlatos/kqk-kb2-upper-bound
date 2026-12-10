import SixthWestStock100

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockHub_0 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+1,s+1) (s+5,s) (s+4,s-2) :=
  sixthWestStockStep_479 size board

#print axioms sixthWestStockHub_0
theorem sixthWestStockHub_1 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+5,s) (s-1,s-2) :=
  sixthWestStockStep_473 size board

#print axioms sixthWestStockHub_1
theorem sixthWestStockHub_2 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+5,s) (s-1,s-2) :=
  sixthWestStockStep_474 size board

#print axioms sixthWestStockHub_2
theorem sixthWestStockHub_3 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+1,s+1) (s+5,s) (s+4,s-3) :=
  sixthWestStockStep_478 size board

#print axioms sixthWestStockHub_3
theorem sixthWestStockHub_4 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+1,s+1) (s+5,s) (s+4,s-4) :=
  sixthWestStockStep_477 size board

#print axioms sixthWestStockHub_4
theorem sixthWestStockHub_5 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+1,s+1) (s+5,s) (s+4,s-5) :=
  sixthWestStockStep_476 size board

#print axioms sixthWestStockHub_5
theorem sixthWestStockHub_6 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+1,s+1) (s+5,s) (s+4,s-6) :=
  sixthWestStockStep_475 size board

#print axioms sixthWestStockHub_6

end OMA.S_oeis_a225551.NearWestRecovery
