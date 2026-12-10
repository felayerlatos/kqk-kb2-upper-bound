import RightStock100
import RightStock101

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockHub_0 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+4,s) (s,s-1) :=
  rightStockStep_903 size board

#print axioms rightStockHub_0
theorem rightStockHub_1 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s+4,s) (s,s-1) :=
  rightStockStep_907 size board

#print axioms rightStockHub_1
theorem rightStockHub_2 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+4,s) (s-1,s-1) :=
  rightStockStep_901 size board

#print axioms rightStockHub_2
theorem rightStockHub_3 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (s-1,s-1) :=
  rightStockStep_909 size board

#print axioms rightStockHub_3
theorem rightStockHub_4 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+4,s) (s-2,s-1) :=
  rightStockStep_896 size board

#print axioms rightStockHub_4
theorem rightStockHub_5 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s+4,s) (s-2,s-1) :=
  rightStockStep_905 size board

#print axioms rightStockHub_5
theorem rightStockHub_6 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-5,s+1) (s+4,s) (s-3,s-1) :=
  rightStockStep_887 size board

#print axioms rightStockHub_6
theorem rightStockHub_7 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+4,s) (s-3,s-1) :=
  rightStockStep_891 size board

#print axioms rightStockHub_7
theorem rightStockHub_8 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+4,s) (s-3,s-1) :=
  rightStockStep_899 size board

#print axioms rightStockHub_8
theorem rightStockHub_9 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-6,s+1) (s+4,s) (s-4,s-1) :=
  rightStockStep_883 size board

#print axioms rightStockHub_9
theorem rightStockHub_10 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-5,s+1) (s+4,s) (s-4,s-1) :=
  rightStockStep_885 size board

#print axioms rightStockHub_10
theorem rightStockHub_11 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+4,s) (s-4,s-1) :=
  rightStockStep_894 size board

#print axioms rightStockHub_11
theorem rightStockHub_12 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-7,s+1) (s+4,s) (s-5,s-1) :=
  rightStockStep_879 size board

#print axioms rightStockHub_12
theorem rightStockHub_13 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-6,s+1) (s+4,s) (s-5,s-1) :=
  rightStockStep_881 size board

#print axioms rightStockHub_13
theorem rightStockHub_14 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+4,s) (s-5,s-1) :=
  rightStockStep_889 size board

#print axioms rightStockHub_14
theorem rightStockHub_15 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+4,s) (s,s-2) :=
  rightStockStep_902 size board

#print axioms rightStockHub_15
theorem rightStockHub_16 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s+4,s) (s,s-2) :=
  rightStockStep_906 size board

#print axioms rightStockHub_16
theorem rightStockHub_17 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+4,s) (s-1,s-2) :=
  rightStockStep_897 size board

#print axioms rightStockHub_17
theorem rightStockHub_18 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+4,s) (s-1,s-2) :=
  rightStockStep_900 size board

#print axioms rightStockHub_18
theorem rightStockHub_19 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (s-1,s-2) :=
  rightStockStep_908 size board

#print axioms rightStockHub_19
theorem rightStockHub_20 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+4,s) (s-2,s-2) :=
  rightStockStep_892 size board

#print axioms rightStockHub_20
theorem rightStockHub_21 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+4,s) (s-2,s-2) :=
  rightStockStep_895 size board

#print axioms rightStockHub_21
theorem rightStockHub_22 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-1,s+1) (s+4,s) (s-2,s-2) :=
  rightStockStep_904 size board

#print axioms rightStockHub_22
theorem rightStockHub_23 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-5,s+1) (s+4,s) (s-3,s-2) :=
  rightStockStep_886 size board

#print axioms rightStockHub_23
theorem rightStockHub_24 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+4,s) (s-3,s-2) :=
  rightStockStep_890 size board

#print axioms rightStockHub_24
theorem rightStockHub_25 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-2,s+1) (s+4,s) (s-3,s-2) :=
  rightStockStep_898 size board

#print axioms rightStockHub_25
theorem rightStockHub_26 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-6,s+1) (s+4,s) (s-4,s-2) :=
  rightStockStep_882 size board

#print axioms rightStockHub_26
theorem rightStockHub_27 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-5,s+1) (s+4,s) (s-4,s-2) :=
  rightStockStep_884 size board

#print axioms rightStockHub_27
theorem rightStockHub_28 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-3,s+1) (s+4,s) (s-4,s-2) :=
  rightStockStep_893 size board

#print axioms rightStockHub_28
theorem rightStockHub_29 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-7,s+1) (s+4,s) (s-5,s-2) :=
  rightStockStep_878 size board

#print axioms rightStockHub_29
theorem rightStockHub_30 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-6,s+1) (s+4,s) (s-5,s-2) :=
  rightStockStep_880 size board

#print axioms rightStockHub_30
theorem rightStockHub_31 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s-4,s+1) (s+4,s) (s-5,s-2) :=
  rightStockStep_888 size board

#print axioms rightStockHub_31

end OMA.S_oeis_a225551.NearWestRecovery
