import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_6_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 29) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 15 9 29) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 35) :
    Win n k (add45 z (-3,6)) (add45 z (2,-1)) z := by
  have h : lane104_686∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_686 := by simp [room96,lane104_686];omega
  have A : 2*z.2+lane104_686.g.p≤(k:ℤ) := by simp [lane104_686];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 13 9 27) :
    Win n k (add45 z (-2,4)) (add45 z (1,-3)) z := by
  have h : lane96_682∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_682 := by simp [room96,lane96_682];omega
  have A : 2*z.2+lane96_682.g.p≤(k:ℤ) := by simp [lane96_682];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-2,4)) (add45 z (1,-2)) z := by
  have h : lane96_348∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_348 := by simp [room96,lane96_348];omega
  have A : 2*z.2+lane96_348.g.p≤(k:ℤ) := by simp [lane96_348];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-2,5)) (add45 z (-6,-2)) z := by
  have h : lane104_654∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_654 := by simp [room96,lane104_654];omega
  have A : 2*z.2+lane104_654.g.p≤(k:ℤ) := by simp [lane104_654];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
    Win n k (add45 z (-2,5)) (add45 z (3,-2)) z := by
  have h : lane104_368∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_368 := by simp [room96,lane104_368];omega
  have A : 2*z.2+lane104_368.g.p≤(k:ℤ) := by simp [lane104_368];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 16 12 34) :
    Win n k (add45 z (-2,6)) (add45 z (-6,-1)) z := by
  have h : lane104_366∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_366 := by simp [room96,lane104_366];omega
  have A : 2*z.2+lane104_366.g.p≤(k:ℤ) := by simp [lane104_366];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 35) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-1,4)) (add45 z (-6,-2)) z := by
  have h : lane104_1034∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1034 := by simp [room96,lane104_1034];omega
  have A : 2*z.2+lane104_1034.g.p≤(k:ℤ) := by simp [lane104_1034];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (-1,4)) (add45 z (2,-3)) z := by
  have h : lane96_678∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_678 := by simp [room96,lane96_678];omega
  have A : 2*z.2+lane96_678.g.p≤(k:ℤ) := by simp [lane96_678];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,4)) (add45 z (3,-2)) z := by
  have h : lane104_466∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_466 := by simp [room96,lane104_466];omega
  have A : 2*z.2+lane104_466.g.p≤(k:ℤ) := by simp [lane104_466];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 30) :
    Win n k (add45 z (-1,5)) (add45 z (-6,-2)) z := by
  have h : lane104_1042∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1042 := by simp [room96,lane104_1042];omega
  have A : 2*z.2+lane104_1042.g.p≤(k:ℤ) := by simp [lane104_1042];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-1,5)) (add45 z (-6,-1)) z := by
  have h : lane104_1032∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1032 := by simp [room96,lane104_1032];omega
  have A : 2*z.2+lane104_1032.g.p≤(k:ℤ) := by simp [lane104_1032];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (-1,5)) (add45 z (-5,-2)) z := by
  have h : lane104_364∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_364 := by simp [room96,lane104_364];omega
  have A : 2*z.2+lane104_364.g.p≤(k:ℤ) := by simp [lane104_364];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (-1,5)) (add45 z (3,-1)) z := by
  have h : lane104_586∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_586 := by simp [room96,lane104_586];omega
  have A : 2*z.2+lane104_586.g.p≤(k:ℤ) := by simp [lane104_586];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (-1,5)) (add45 z (4,-2)) z := by
  have h : lane104_298∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_298 := by simp [room96,lane104_298];omega
  have A : 2*z.2+lane104_298.g.p≤(k:ℤ) := by simp [lane104_298];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-1,6)) (add45 z (-6,-1)) z := by
  have h : lane104_1040∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1040 := by simp [room96,lane104_1040];omega
  have A : 2*z.2+lane104_1040.g.p≤(k:ℤ) := by simp [lane104_1040];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-1,6)) (add45 z (2,-1)) z := by
  have h : lane104_732∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_732 := by simp [room96,lane104_732];omega
  have A : 2*z.2+lane104_732.g.p≤(k:ℤ) := by simp [lane104_732];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 12 18 35) :
    Win n k (add45 z (-1,6)) (add45 z (4,-1)) z := by
  have h : lane104_44∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_44 := by simp [room96,lane104_44];omega
  have A : 2*z.2+lane104_44.g.p≤(k:ℤ) := by simp [lane104_44];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (0,3)) (add45 z (-3,-4)) z := by
  have h : lane96_675∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_675 := by simp [room96,lane96_675];omega
  have A : 2*z.2+lane96_675.g.p≤(k:ℤ) := by simp [lane96_675];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (0,4)) (add45 z (-5,-2)) z := by
  have h : lane104_301∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_301 := by simp [room96,lane104_301];omega
  have A : 2*z.2+lane104_301.g.p≤(k:ℤ) := by simp [lane104_301];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,4)) (add45 z (-4,-2)) z := by
  have h : lane104_375∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_375 := by simp [room96,lane104_375];omega
  have A : 2*z.2+lane104_375.g.p≤(k:ℤ) := by simp [lane104_375];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,4)) (add45 z (-1,-3)) z := by
  have h : lane104_931∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_931 := by simp [room96,lane104_931];omega
  have A : 2*z.2+lane104_931.g.p≤(k:ℤ) := by simp [lane104_931];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,4)) (add45 z (3,-2)) z := by
  have h : lane96_318∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_318 := by simp [room96,lane96_318];omega
  have A : 2*z.2+lane96_318.g.p≤(k:ℤ) := by simp [lane96_318];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (0,4)) (add45 z (4,-2)) z := by
  have h : lane104_374∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_374 := by simp [room96,lane104_374];omega
  have A : 2*z.2+lane104_374.g.p≤(k:ℤ) := by simp [lane104_374];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (0,5)) (add45 z (-5,-2)) z := by
  have h : lane104_1031∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1031 := by simp [room96,lane104_1031];omega
  have A : 2*z.2+lane104_1031.g.p≤(k:ℤ) := by simp [lane104_1031];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,5)) (add45 z (-4,-1)) z := by
  have h : lane104_25∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_25 := by simp [room96,lane104_25];omega
  have A : 2*z.2+lane104_25.g.p≤(k:ℤ) := by simp [lane104_25];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 31) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,5)) (add45 z (-1,-2)) z := by
  have h : lane104_15∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_15 := by simp [room96,lane104_15];omega
  have A : 2*z.2+lane104_15.g.p≤(k:ℤ) := by simp [lane104_15];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (0,5)) (add45 z (3,-1)) z := by
  have h : lane96_166∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_166 := by simp [room96,lane96_166];omega
  have A : 2*z.2+lane96_166.g.p≤(k:ℤ) := by simp [lane96_166];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_62 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_63 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_64 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_65 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_66 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_67 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_68 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_69 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (0,6)) (add45 z (-3,-1)) z := by
  have h : lane104_23∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_23 := by simp [room96,lane104_23];omega
  have A : 2*z.2+lane104_23.g.p≤(k:ℤ) := by simp [lane104_23];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_70 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 16 12 33) :
    Win n k (add45 z (0,6)) (add45 z (-3,-1)) z := by
  have h : lane104_23∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_23 := by simp [room96,lane104_23];omega
  have A : 2*z.2+lane104_23.g.p≤(k:ℤ) := by simp [lane104_23];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_71 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_72 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_73 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 12 18 35) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_74 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_75 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_76 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (1,3)) (add45 z (-2,-4)) z := by
  have h : lane96_727∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_727 := by simp [room96,lane96_727];omega
  have A : 2*z.2+lane96_727.g.p≤(k:ℤ) := by simp [lane96_727];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_77 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (1,4)) (add45 z (-4,-2)) z := by
  have h : lane104_1039∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1039 := by simp [room96,lane104_1039];omega
  have A : 2*z.2+lane104_1039.g.p≤(k:ℤ) := by simp [lane104_1039];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_78 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,4)) (add45 z (-3,-2)) z := by
  have h : lane104_467∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_467 := by simp [room96,lane104_467];omega
  have A : 2*z.2+lane104_467.g.p≤(k:ℤ) := by simp [lane104_467];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_79 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (1,4)) (add45 z (-2,-3)) z := by
  have h : lane96_679∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_679 := by simp [room96,lane96_679];omega
  have A : 2*z.2+lane96_679.g.p≤(k:ℤ) := by simp [lane96_679];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_80 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (1,4)) (add45 z (4,-2)) z := by
  have h : lane96_383∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_383 := by simp [room96,lane96_383];omega
  have A : 2*z.2+lane96_383.g.p≤(k:ℤ) := by simp [lane96_383];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_81 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (1,4)) (add45 z (5,-2)) z := by
  have h : lane104_155∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_155 := by simp [room96,lane104_155];omega
  have A : 2*z.2+lane104_155.g.p≤(k:ℤ) := by simp [lane104_155];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_82 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_83 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_84 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (1,5)) (add45 z (-4,-1)) z := by
  have h : lane104_315∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_315 := by simp [room96,lane104_315];omega
  have A : 2*z.2+lane104_315.g.p≤(k:ℤ) := by simp [lane104_315];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_85 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_86 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_87 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_88 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_89 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_90 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_91 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_92 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_93 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_94 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (1,5)) (add45 z (5,-1)) z := by
  have h : lane104_47∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_47 := by simp [room96,lane104_47];omega
  have A : 2*z.2+lane104_47.g.p≤(k:ℤ) := by simp [lane104_47];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_95 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_96 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_97 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_98 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_99 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_100 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_101 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_102 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_103 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (2,3)) (add45 z (-1,-4)) z := by
  have h : lane96_685∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_685 := by simp [room96,lane96_685];omega
  have A : 2*z.2+lane96_685.g.p≤(k:ℤ) := by simp [lane96_685];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_104 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (2,4)) (add45 z (-2,-3)) z := by
  have h : lane104_989∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_989 := by simp [room96,lane104_989];omega
  have A : 2*z.2+lane104_989.g.p≤(k:ℤ) := by simp [lane104_989];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_105 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (2,4)) (add45 z (-2,-3)) z := by
  have h : lane104_989∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_989 := by simp [room96,lane104_989];omega
  have A : 2*z.2+lane104_989.g.p≤(k:ℤ) := by simp [lane104_989];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_106 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (2,4)) (add45 z (-1,-3)) z := by
  have h : lane96_683∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_683 := by simp [room96,lane96_683];omega
  have A : 2*z.2+lane96_683.g.p≤(k:ℤ) := by simp [lane96_683];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_107 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (2,4)) (add45 z (1,-3)) z := by
  have h : lane104_935∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_935 := by simp [room96,lane104_935];omega
  have A : 2*z.2+lane104_935.g.p≤(k:ℤ) := by simp [lane104_935];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_108 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (2,4)) (add45 z (5,-2)) z := by
  have h : lane96_439∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_439 := by simp [room96,lane96_439];omega
  have A : 2*z.2+lane96_439.g.p≤(k:ℤ) := by simp [lane96_439];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_109 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (2,5)) (add45 z (-3,-2)) z := by
  have h : lane104_369∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_369 := by simp [room96,lane104_369];omega
  have A : 2*z.2+lane104_369.g.p≤(k:ℤ) := by simp [lane104_369];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_110 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (2,5)) (add45 z (-3,-2)) z := by
  have h : lane104_369∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_369 := by simp [room96,lane104_369];omega
  have A : 2*z.2+lane104_369.g.p≤(k:ℤ) := by simp [lane104_369];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_111 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (2,5)) (add45 z (-2,-1)) z := by
  have h : lane104_479∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_479 := by simp [room96,lane104_479];omega
  have A : 2*z.2+lane104_479.g.p≤(k:ℤ) := by simp [lane104_479];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_112 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (2,5)) (add45 z (-1,-2)) z := by
  have h : lane96_729∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_729 := by simp [room96,lane96_729];omega
  have A : 2*z.2+lane96_729.g.p≤(k:ℤ) := by simp [lane96_729];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_113 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (2,5)) (add45 z (-1,-2)) z := by
  have h : lane96_729∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_729 := by simp [room96,lane96_729];omega
  have A : 2*z.2+lane96_729.g.p≤(k:ℤ) := by simp [lane96_729];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_114 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (2,5)) (add45 z (1,-2)) z := by
  have h : lane104_933∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_933 := by simp [room96,lane104_933];omega
  have A : 2*z.2+lane104_933.g.p≤(k:ℤ) := by simp [lane104_933];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_115 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (2,5)) (add45 z (5,-1)) z := by
  have h : lane96_417∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_417 := by simp [room96,lane96_417];omega
  have A : 2*z.2+lane96_417.g.p≤(k:ℤ) := by simp [lane96_417];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_116 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (2,5)) (add45 z (6,-2)) z := by
  have h : lane104_655∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_655 := by simp [room96,lane104_655];omega
  have A : 2*z.2+lane104_655.g.p≤(k:ℤ) := by simp [lane104_655];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_117 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_118 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_119 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_120 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_121 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (2,6)) (add45 z (6,-1)) z := by
  have h : lane104_367∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_367 := by simp [room96,lane104_367];omega
  have A : 2*z.2+lane104_367.g.p≤(k:ℤ) := by simp [lane104_367];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_122 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (3,4)) (add45 z (-1,-3)) z := by
  have h : lane104_991∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_991 := by simp [room96,lane104_991];omega
  have A : 2*z.2+lane104_991.g.p≤(k:ℤ) := by simp [lane104_991];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_123 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (3,4)) (add45 z (-1,-3)) z := by
  have h : lane104_991∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_991 := by simp [room96,lane104_991];omega
  have A : 2*z.2+lane104_991.g.p≤(k:ℤ) := by simp [lane104_991];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_124 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (3,5)) (add45 z (-1,-2)) z := by
  have h : lane104_709∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_709 := by simp [room96,lane104_709];omega
  have A : 2*z.2+lane104_709.g.p≤(k:ℤ) := by simp [lane104_709];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_125 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (3,6)) (add45 z (-2,-1)) z := by
  have h : lane104_687∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_687 := by simp [room96,lane104_687];omega
  have A : 2*z.2+lane104_687.g.p≤(k:ℤ) := by simp [lane104_687];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_126 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (3,6)) (add45 z (-2,-1)) z := by
  have h : lane104_687∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_687 := by simp [room96,lane104_687];omega
  have A : 2*z.2+lane104_687.g.p≤(k:ℤ) := by simp [lane104_687];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_127 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-3,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,6)) (q:=(1,-2))
      (u:=(-3,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_1 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_9 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_16 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_128 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (-3,6)) (add45 z (2,-1)) z := by
  have h : lane104_686∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_686 := by simp [room96,lane104_686];omega
  have A : 2*z.2+lane104_686.g.p≤(k:ℤ) := by simp [lane104_686];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_129 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-2,4)) (add45 z (1,-3)) z := by
  have h : lane96_682∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_682 := by simp [room96,lane96_682];omega
  have A : 2*z.2+lane96_682.g.p≤(k:ℤ) := by simp [lane96_682];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_130 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 30) :
    Win n k (add45 z (-2,5)) (add45 z (-7,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,5)) (q:=(-7,-2))
      (u:=(-2,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_6 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,4)=(-2,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_19 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,4)=(-2,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_35 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,6)=(-2,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_131 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_132 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-2,5)) (add45 z (3,-2)) z := by
  have h : lane104_368∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_368 := by simp [room96,lane104_368];omega
  have A : 2*z.2+lane104_368.g.p≤(k:ℤ) := by simp [lane104_368];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_133 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-2,6)) (add45 z (-7,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(-7,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_38 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_3 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_28 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_134 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-2,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(1,-2))
      (u:=(-3,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_0 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_8 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_15 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_135 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-2,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(1,-2))
      (u:=(-3,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_1 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_9 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_16 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_136 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-2,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(1,-2))
      (u:=(-3,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_10 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_17 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_137 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_138 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-1,4)) (add45 z (1,-3)) z := by
  have h : lane96_668∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_668 := by simp [room96,lane96_668];omega
  have A : 2*z.2+lane96_668.g.p≤(k:ℤ) := by simp [lane96_668];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_139 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-1,4)) (add45 z (2,-3)) z := by
  have h : lane96_678∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_678 := by simp [room96,lane96_678];omega
  have A : 2*z.2+lane96_678.g.p≤(k:ℤ) := by simp [lane96_678];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_140 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-1,5)) (add45 z (-6,-2)) z := by
  have h : lane104_1042∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1042 := by simp [room96,lane104_1042];omega
  have A : 2*z.2+lane104_1042.g.p≤(k:ℤ) := by simp [lane104_1042];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_141 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (-1,5)) (add45 z (-6,-2)) z := by
  have h : lane104_1042∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1042 := by simp [room96,lane104_1042];omega
  have A : 2*z.2+lane104_1042.g.p≤(k:ℤ) := by simp [lane104_1042];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_142 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_143 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (-1,5)) (add45 z (4,-2)) z := by
  have h : lane104_298∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_298 := by simp [room96,lane104_298];omega
  have A : 2*z.2+lane104_298.g.p≤(k:ℤ) := by simp [lane104_298];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_144 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (-1,6)) (add45 z (-6,-1)) z := by
  have h : lane104_1040∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1040 := by simp [room96,lane104_1040];omega
  have A : 2*z.2+lane104_1040.g.p≤(k:ℤ) := by simp [lane104_1040];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_145 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-1,6)) (add45 z (-6,-1)) z := by
  have h : lane104_1040∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1040 := by simp [room96,lane104_1040];omega
  have A : 2*z.2+lane104_1040.g.p≤(k:ℤ) := by simp [lane104_1040];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_146 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-1,6)) (add45 z (2,-1)) z := by
  have h : lane104_732∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_732 := by simp [room96,lane104_732];omega
  have A : 2*z.2+lane104_732.g.p≤(k:ℤ) := by simp [lane104_732];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_147 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (-1,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(3,-2))
      (u:=(-1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_71 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_12 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_56 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_148 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_149 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (-1,6)) (add45 z (4,-1)) z := by
  have h : lane104_44∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_44 := by simp [room96,lane104_44];omega
  have A : 2*z.2+lane104_44.g.p≤(k:ℤ) := by simp [lane104_44];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_150 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
    Win n k (add45 z (-1,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(2,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_40 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_4 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_31 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_151 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 36) :
    Win n k (add45 z (-1,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(3,-1))
      (u:=(-2,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_5 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,6)=(-2,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_41 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_13 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_33 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_152 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (0,4)) (add45 z (2,-3)) z := by
  have h : lane96_462∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_462 := by simp [room96,lane96_462];omega
  have A : 2*z.2+lane96_462.g.p≤(k:ℤ) := by simp [lane96_462];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_153 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (0,5)) (add45 z (-5,-2)) z := by
  have h : lane104_1031∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1031 := by simp [room96,lane104_1031];omega
  have A : 2*z.2+lane104_1031.g.p≤(k:ℤ) := by simp [lane104_1031];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_154 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (0,5)) (add45 z (-5,-2)) z := by
  have h : lane104_1031∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1031 := by simp [room96,lane104_1031];omega
  have A : 2*z.2+lane104_1031.g.p≤(k:ℤ) := by simp [lane104_1031];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_155 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_156 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_157 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_158 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_159 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_160 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (0,6)) (add45 z (-5,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-5,-2))
      (u:=(0,6)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_34 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_95 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_48 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_21 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_82 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_161 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (0,6)) (add45 z (-5,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-5,-1))
      (u:=(0,5)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,5) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_22 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,5)=(0,5) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_84 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,5)=(0,5) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_43 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,4)=(0,5) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_18 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,4)=(0,5) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_77 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,4)=(0,5) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_162 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (0,6)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(2,-1))
      (u:=(-1,5)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,5) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_57 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,5)=(-1,5) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_7 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,4)=(-1,5) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_46 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_163 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (0,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(3,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_36 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_98 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_58 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_24 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_89 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_164 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (0,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(3,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_37 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_99 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_59 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_25 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_90 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_165 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (0,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(3,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_38 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_100 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_62 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_28 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_91 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_166 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (0,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(3,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_39 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_101 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_63 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_29 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_92 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_167 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_168 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_169 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
    Win n k (add45 z (0,7)) (add45 z (-5,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(-5,-1))
      (u:=(-1,6)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_14 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_67 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_23 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_11 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_50 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_170 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (0,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,-1))
      (u:=(-1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_15 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_72 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_26 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_60 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_171 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 36) :
    Win n k (add45 z (0,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,-1))
      (u:=(-1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_16 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_73 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_27 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_61 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_172 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (0,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,-1))
      (u:=(-1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_17 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_75 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_30 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_64 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_173 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_174 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_175 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (1,5)) (add45 z (-2,-3)) z := by
  have h : lane96_651∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_651 := by simp [room96,lane96_651];omega
  have A : 2*z.2+lane96_651.g.p≤(k:ℤ) := by simp [lane96_651];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_176 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (1,5)) (add45 z (-2,-3)) z := by
  have h : lane96_651∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_651 := by simp [room96,lane96_651];omega
  have A : 2*z.2+lane96_651.g.p≤(k:ℤ) := by simp [lane96_651];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_177 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (1,5)) (add45 z (3,-2)) z := by
  have h : lane96_653∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_653 := by simp [room96,lane96_653];omega
  have A : 2*z.2+lane96_653.g.p≤(k:ℤ) := by simp [lane96_653];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_178 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (1,5)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,5)) (q:=(4,-2))
      (u:=(1,5)) (v:=(0,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,5) (0,-2)=[(1,0),(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_55 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (-1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_114 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_45 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (-1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_107 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_179 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_180 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (1,6)) (add45 z (-4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(-4,-2))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_66 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_117 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_85 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_49 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_181 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_182 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_183 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (1,6)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(4,-2))
      (u:=(1,6)) (v:=(5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_74 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_121 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_92 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_63 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_116 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_184 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (1,6)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(4,-1))
      (u:=(0,5)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,5) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_32 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,5)=(0,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_94 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,5)=(0,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_47 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,4)=(0,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_20 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,4)=(0,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_81 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,4)=(0,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_185 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_186 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (1,7)) (add45 z (-2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(-2,-1))
      (u:=(1,6)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_69 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_53 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_112 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_187 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 34) :
    Win n k (add45 z (1,7)) (add45 z (-2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(-2,-1))
      (u:=(1,6)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_70 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_54 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_113 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_188 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (1,7)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(4,-1))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_40 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_102 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_65 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_31 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_93 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_189 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (2,5)) (add45 z (-3,-2)) z := by
  have h : lane104_369∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_369 := by simp [room96,lane104_369];omega
  have A : 2*z.2+lane104_369.g.p≤(k:ℤ) := by simp [lane104_369];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_190 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (2,5)) (add45 z (-2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,5)) (q:=(-2,-3))
      (u:=(1,4)) (v:=(-2,-3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,4) (-2,-3)=[(-1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_106 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,4)=(1,4) := by decide
      have q : add45 (-1,0) (-1,-3)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_76 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,3)=(1,4) := by decide
      have q : add45 (0,1) (-2,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_42 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,3)=(1,4) := by decide
      have q : add45 (1,1) (-3,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_53 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,5)=(1,4) := by decide
      have q : add45 (1,-1) (-3,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_103 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,3)=(1,4) := by decide
      have q : add45 (-1,1) (-1,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_112 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,5)=(1,4) := by decide
      have q : add45 (-1,-1) (-1,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_191 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (2,5)) (add45 z (-1,-3)) z := by
  have h : lane96_691∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_691 := by simp [room96,lane96_691];omega
  have A : 2*z.2+lane96_691.g.p≤(k:ℤ) := by simp [lane96_691];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_192 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (2,5)) (add45 z (-1,-3)) z := by
  have h : lane96_691∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_691 := by simp [room96,lane96_691];omega
  have A : 2*z.2+lane96_691.g.p≤(k:ℤ) := by simp [lane96_691];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_6_193 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (2,5)) (add45 z (3,-2)) z := by
  have h : lane104_1091∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1091 := by simp [room96,lane104_1091];omega
  have A : 2*z.2+lane104_1091.g.p≤(k:ℤ) := by simp [lane104_1091];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_194 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (2,5)) (add45 z (3,-2)) z := by
  have h : lane104_1091∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1091 := by simp [room96,lane104_1091];omega
  have A : 2*z.2+lane104_1091.g.p≤(k:ℤ) := by simp [lane104_1091];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_195 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (2,5)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,5)) (q:=(4,-2))
      (u:=(2,5)) (v:=(-2,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,5) (-2,-2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_86 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,5)=(2,5) := by decide
      have q : add45 (1,0) (-3,-2)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_124 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,5)=(2,5) := by decide
      have q : add45 (-1,0) (-1,-2)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_104 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-2,-3)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_118 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,6)=(2,5) := by decide
      have q : add45 (0,-1) (-2,-1)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_97 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,6)=(2,5) := by decide
      have q : add45 (1,-1) (-3,-1)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_122 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,4)=(2,5) := by decide
      have q : add45 (-1,1) (-1,-3)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_196 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (2,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-3,-2))
      (u:=(2,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_95 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,6)=(2,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_125 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,6)=(2,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_109 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_82 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_197 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (2,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-3,-2))
      (u:=(2,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_96 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,6)=(2,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_126 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,6)=(2,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_110 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_83 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_198 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (2,6)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-3,-1))
      (u:=(1,5)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,5) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_52 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_111 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_78 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_44 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_199 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (2,6)) (add45 z (3,-1)) z := by
  have h : lane104_1089∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1089 := by simp [room96,lane104_1089];omega
  have A : 2*z.2+lane104_1089.g.p≤(k:ℤ) := by simp [lane104_1089];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_200 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (2,6)) (add45 z (3,-1)) z := by
  have h : lane104_1089∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1089 := by simp [room96,lane104_1089];omega
  have A : 2*z.2+lane104_1089.g.p≤(k:ℤ) := by simp [lane104_1089];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_6_201 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (2,6)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(4,-1))
      (u:=(1,5)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,5) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_57 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_115 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_80 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_46 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_108 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_202 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (2,7)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(-3,-1))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_67 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_119 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_87 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_50 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_203 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (2,7)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(-3,-1))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_68 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_120 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_88 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_51 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_204 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (2,7)) (add45 z (-2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(-2,-1))
      (u:=(1,6)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_69 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_53 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_112 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_205 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (3,5)) (add45 z (-1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,5)) (q:=(-1,-3))
      (u:=(2,4)) (v:=(-1,-3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,4) (-1,-3)=[(1,0),(0,1),(0,-1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_79 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,4)=(2,4) := by decide
      have q : add45 (1,0) (-2,-3)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_103 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,3)=(2,4) := by decide
      have q : add45 (0,1) (-1,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_112 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,5)=(2,4) := by decide
      have q : add45 (0,-1) (-1,-2)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_76 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,3)=(2,4) := by decide
      have q : add45 (1,1) (-2,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_206 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (4,6)) (add45 z (-1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,6)) (q:=(-1,-2))
      (u:=(3,5)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,5) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_123 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,4)=(3,5) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_105 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,4)=(3,5) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_120 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,6)=(3,5) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_207 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (-2,6)) (add45 z (1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(1,-3))
      (u:=(-2,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_128 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,6)=(-2,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_149 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_132 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_143 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_208 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-1,6)) (add45 z (-7,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(-7,-2))
      (u:=(-1,6)) (v:=(-6,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (-6,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_133 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (-7,-1)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_161 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (-5,-1)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_140 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (-6,-2)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_130 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (-7,-2)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_153 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (-5,-2)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_209 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (-1,6)) (add45 z (1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(1,-3))
      (u:=(-1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_137 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_168 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_142 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_159 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_210 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-1,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(1,-2))
      (u:=(-2,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_129 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,4)=(-2,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_139 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,4)=(-2,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_146 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,6)=(-2,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_211 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (-1,6)) (add45 z (2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(2,-3))
      (u:=(-1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_167 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_131 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_157 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_212 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
    Win n k (add45 z (-1,7)) (add45 z (-7,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(-7,-1))
      (u:=(-1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_172 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_136 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_165 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_213 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,7)) (add45 z (2,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(2,6))
      (u:=(-1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_170 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_134 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_163 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_214 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 37) :
    Win n k (add45 z (-1,8)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,8)) (q:=(2,-1))
      (u:=(-2,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_151 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,7)=(-2,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_127 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,6)=(-2,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_147 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,6)=(-2,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_215 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (0,6)) (add45 z (-6,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-6,-2))
      (u:=(0,6)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_144 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_181 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_153 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_140 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_173 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_216 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (0,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(1,-2))
      (u:=(-1,5)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,5) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_138 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,4)=(-1,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_152 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_162 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,6)=(-1,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_217 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (0,6)) (add45 z (2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(2,-3))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_148 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_185 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_159 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_142 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_179 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_218 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,7)) (add45 z (3,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,6))
      (u:=(0,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_150 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_188 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_166 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_183 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_219 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 37) :
    Win n k (add45 z (0,8)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,8)) (q:=(2,-1))
      (u:=(-1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_171 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_135 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_164 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_220 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (1,6)) (add45 z (-5,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(-5,-2))
      (u:=(1,6)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_161 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_198 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_173 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_153 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_189 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_221 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (1,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(3,-2))
      (u:=(1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_199 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_155 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_193 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_222 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (1,7)) (add45 z (-5,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(-5,-1))
      (u:=(0,6)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_145 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_182 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_154 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_141 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_174 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_223 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
    Win n k (add45 z (1,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(2,-1))
      (u:=(1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_200 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_156 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_194 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_224 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (1,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(3,-1))
      (u:=(0,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_146 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_184 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_158 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_178 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_225 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,7)) (add45 z (3,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(3,6))
      (u:=(1,7)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_169 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,7)=(1,7) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_202 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,7)=(1,7) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_180 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,6)=(1,7) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_160 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_196 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_226 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (2,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(3,-2))
      (u:=(2,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_191 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_175 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_186 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,7)=(2,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_227 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (2,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(3,-2))
      (u:=(2,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_192 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_176 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_187 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,7)=(2,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_228 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (2,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(3,-1))
      (u:=(1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_162 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_201 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_177 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_195 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_229 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (3,6)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,6)) (q:=(4,-2))
      (u:=(3,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_205 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,5)=(3,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_190 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,5)=(3,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_204 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,7)=(3,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_230 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (3,7)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,7)) (q:=(4,-1))
      (u:=(3,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_203 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,7)=(3,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_197 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,6)=(3,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_206 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (4,6)=(3,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_231 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,7)) (add45 z (1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,7)) (q:=(1,6))
      (u:=(-2,7)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,7) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_207 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,6)=(-2,7) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_211 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,6)=(-2,7) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_214 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,8)=(-2,7) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_232 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,7)) (add45 z (1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(1,6))
      (u:=(-1,7)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_209 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,6)=(-1,7) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_217 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_219 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,8)=(-1,7) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_233 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,7)) (add45 z (1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(1,6))
      (u:=(0,7)) (v:=(-6,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (-6,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_212 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (-7,-1)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_222 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (-5,-1)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_215 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (-6,-2)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_208 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,6)=(0,7) := by decide
      have q : add45 (1,1) (-7,-2)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_220 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (-5,-2)=(-6,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_234 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,7)) (add45 z (2,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(2,6))
      (u:=(0,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_224 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_210 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,6)=(0,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_221 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_235 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,7)) (add45 z (2,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(2,6))
      (u:=(1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_228 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,7)=(1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_216 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_226 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_6_236 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,7)) (add45 z (3,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(3,6))
      (u:=(2,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_223 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,7)=(2,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_230 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,7)=(2,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_227 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,6)=(2,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_6_229 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,6)=(2,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem lipHub107_6_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,7)) (add45 z (1,6)) z :=
  lipNode107_6_231 fit

#print axioms lipHub107_6_1_1
theorem lipHub107_6_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,7)) (add45 z (1,6)) z :=
  lipNode107_6_232 fit

#print axioms lipHub107_6_2_1
theorem lipHub107_6_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,7)) (add45 z (2,6)) z :=
  lipNode107_6_213 fit

#print axioms lipHub107_6_2_2
theorem lipHub107_6_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,7)) (add45 z (1,6)) z :=
  lipNode107_6_233 fit

#print axioms lipHub107_6_3_1
theorem lipHub107_6_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,7)) (add45 z (2,6)) z :=
  lipNode107_6_234 fit

#print axioms lipHub107_6_3_2
theorem lipHub107_6_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,7)) (add45 z (3,6)) z :=
  lipNode107_6_218 fit

#print axioms lipHub107_6_3_3
theorem lipHub107_6_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,7)) (add45 z (2,6)) z :=
  lipNode107_6_235 fit

#print axioms lipHub107_6_4_2
theorem lipHub107_6_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,7)) (add45 z (3,6)) z :=
  lipNode107_6_225 fit

#print axioms lipHub107_6_4_3
theorem lipHub107_6_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,7)) (add45 z (3,6)) z :=
  lipNode107_6_236 fit

#print axioms lipHub107_6_5_3
end OMA.S_oeis_a225551.SolUpper107
