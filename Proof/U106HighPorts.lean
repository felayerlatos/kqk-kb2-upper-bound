import U106High000
import U106High101

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem hubHigh106_0 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s-1,s-2) :=
  high106_205 size board

#print axioms hubHigh106_0
theorem hubHigh106_1 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s-1,s-1) :=
  high106_206 size board

#print axioms hubHigh106_1
theorem hubHigh106_2 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s,s-2) :=
  high106_207 size board

#print axioms hubHigh106_2
theorem hubHigh106_3 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s,s+1) (s+3,s) (s+1,s-1) :=
  high106_208 size board

#print axioms hubHigh106_3
theorem hubHigh106_4 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-3,s+1) (s+3,s) (s-2,s-1) :=
  high106_212 size board

#print axioms hubHigh106_4
theorem hubHigh106_5 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-2,s+1) (s+3,s) (s-2,s-1) :=
  high106_215 size board

#print axioms hubHigh106_5
theorem hubHigh106_6 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-1,s+1) (s+3,s) (s-2,s-1) :=
  high106_217 size board

#print axioms hubHigh106_6
theorem hubHigh106_7 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-4,s+1) (s+3,s) (s-3,s-2) :=
  high106_209 size board

#print axioms hubHigh106_7
theorem hubHigh106_8 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-3,s+1) (s+3,s) (s-3,s-2) :=
  high106_210 size board

#print axioms hubHigh106_8
theorem hubHigh106_9 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-2,s+1) (s+3,s) (s-3,s-2) :=
  high106_213 size board

#print axioms hubHigh106_9
theorem hubHigh106_10 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-3,s+1) (s+3,s) (s-2,s-2) :=
  high106_211 size board

#print axioms hubHigh106_10
theorem hubHigh106_11 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-2,s+1) (s+3,s) (s-2,s-2) :=
  high106_214 size board

#print axioms hubHigh106_11
theorem hubHigh106_12 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-0).toNat (s-1,s+1) (s+3,s) (s-2,s-2) :=
  high106_216 size board

#print axioms hubHigh106_12

end OMA.S_oeis_a225551.SolUpper106
