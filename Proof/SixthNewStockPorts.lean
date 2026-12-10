import SixthNewStock100

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockHub_0 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+5,s) (s+1,s-1) :=
  sixthNewStockStep_351 size board

#print axioms sixthNewStockHub_0
theorem sixthNewStockHub_1 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+5,s) (s-1,s-1) :=
  sixthNewStockStep_346 size board

#print axioms sixthNewStockHub_1
theorem sixthNewStockHub_2 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+5,s) (s-1,s-1) :=
  sixthNewStockStep_349 size board

#print axioms sixthNewStockHub_2
theorem sixthNewStockHub_3 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+5,s) (s-2,s-1) :=
  sixthNewStockStep_343 size board

#print axioms sixthNewStockHub_3
theorem sixthNewStockHub_4 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s+5,s) (s-2,s-1) :=
  sixthNewStockStep_348 size board

#print axioms sixthNewStockHub_4
theorem sixthNewStockHub_5 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+5,s) (s-3,s-1) :=
  sixthNewStockStep_339 size board

#print axioms sixthNewStockHub_5
theorem sixthNewStockHub_6 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+5,s) (s-3,s-1) :=
  sixthNewStockStep_345 size board

#print axioms sixthNewStockHub_6
theorem sixthNewStockHub_7 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-5,s+1) (s+5,s) (s-4,s-1) :=
  sixthNewStockStep_337 size board

#print axioms sixthNewStockHub_7
theorem sixthNewStockHub_8 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+5,s) (s-4,s-1) :=
  sixthNewStockStep_341 size board

#print axioms sixthNewStockHub_8
theorem sixthNewStockHub_9 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+5,s) (s+1,s-2) :=
  sixthNewStockStep_350 size board

#print axioms sixthNewStockHub_9
theorem sixthNewStockHub_10 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+5,s) (s-2,s-2) :=
  sixthNewStockStep_342 size board

#print axioms sixthNewStockHub_10
theorem sixthNewStockHub_11 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s+5,s) (s-2,s-2) :=
  sixthNewStockStep_347 size board

#print axioms sixthNewStockHub_11
theorem sixthNewStockHub_12 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+5,s) (s-3,s-2) :=
  sixthNewStockStep_338 size board

#print axioms sixthNewStockHub_12
theorem sixthNewStockHub_13 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+5,s) (s-3,s-2) :=
  sixthNewStockStep_344 size board

#print axioms sixthNewStockHub_13
theorem sixthNewStockHub_14 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-5,s+1) (s+5,s) (s-4,s-2) :=
  sixthNewStockStep_336 size board

#print axioms sixthNewStockHub_14
theorem sixthNewStockHub_15 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+5,s) (s-4,s-2) :=
  sixthNewStockStep_340 size board

#print axioms sixthNewStockHub_15

end OMA.S_oeis_a225551.NearWestRecovery
