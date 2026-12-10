import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_7_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 29) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 29) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 32) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 32) :
    Win n k (add45 z (-3,6)) (add45 z (2,-1)) z := by
  have h : lane104_686∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_686 := by simp [room96,lane104_686];omega
  have A : 2*z.2+lane104_686.g.p≤(k:ℤ) := by simp [lane104_686];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (-3,6)) (add45 z (2,-1)) z := by
  have h : lane104_686∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_686 := by simp [room96,lane104_686];omega
  have A : 2*z.2+lane104_686.g.p≤(k:ℤ) := by simp [lane104_686];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (-2,4)) (add45 z (1,-2)) z := by
  have h : lane96_348∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_348 := by simp [room96,lane96_348];omega
  have A : 2*z.2+lane96_348.g.p≤(k:ℤ) := by simp [lane96_348];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (-2,4)) (add45 z (1,-2)) z := by
  have h : lane96_348∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_348 := by simp [room96,lane96_348];omega
  have A : 2*z.2+lane96_348.g.p≤(k:ℤ) := by simp [lane96_348];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 28) :
    Win n k (add45 z (-2,5)) (add45 z (-6,-2)) z := by
  have h : lane104_654∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_654 := by simp [room96,lane104_654];omega
  have A : 2*z.2+lane104_654.g.p≤(k:ℤ) := by simp [lane104_654];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (-2,5)) (add45 z (3,-2)) z := by
  have h : lane104_368∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_368 := by simp [room96,lane104_368];omega
  have A : 2*z.2+lane104_368.g.p≤(k:ℤ) := by simp [lane104_368];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-2,5)) (add45 z (3,-2)) z := by
  have h : lane104_368∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_368 := by simp [room96,lane104_368];omega
  have A : 2*z.2+lane104_368.g.p≤(k:ℤ) := by simp [lane104_368];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 30) :
    Win n k (add45 z (-2,6)) (add45 z (-6,-1)) z := by
  have h : lane104_366∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_366 := by simp [room96,lane104_366];omega
  have A : 2*z.2+lane104_366.g.p≤(k:ℤ) := by simp [lane104_366];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 32) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 32) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 33) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 34) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-1,4)) (add45 z (1,-2)) z := by
  have h : lane96_406∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_406 := by simp [room96,lane96_406];omega
  have A : 2*z.2+lane96_406.g.p≤(k:ℤ) := by simp [lane96_406];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (-1,4)) (add45 z (3,-2)) z := by
  have h : lane104_466∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_466 := by simp [room96,lane104_466];omega
  have A : 2*z.2+lane104_466.g.p≤(k:ℤ) := by simp [lane104_466];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (-1,4)) (add45 z (3,-2)) z := by
  have h : lane104_466∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_466 := by simp [room96,lane104_466];omega
  have A : 2*z.2+lane104_466.g.p≤(k:ℤ) := by simp [lane104_466];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 28) :
    Win n k (add45 z (-1,5)) (add45 z (-6,-2)) z := by
  have h : lane104_1042∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1042 := by simp [room96,lane104_1042];omega
  have A : 2*z.2+lane104_1042.g.p≤(k:ℤ) := by simp [lane104_1042];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 13 9 26) :
    Win n k (add45 z (-1,5)) (add45 z (-5,-2)) z := by
  have h : lane104_364∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_364 := by simp [room96,lane104_364];omega
  have A : 2*z.2+lane104_364.g.p≤(k:ℤ) := by simp [lane104_364];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (-1,5)) (add45 z (-5,-2)) z := by
  have h : lane104_364∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_364 := by simp [room96,lane104_364];omega
  have A : 2*z.2+lane104_364.g.p≤(k:ℤ) := by simp [lane104_364];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 28) :
    Win n k (add45 z (-1,5)) (add45 z (-5,-2)) z := by
  have h : lane104_364∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_364 := by simp [room96,lane104_364];omega
  have A : 2*z.2+lane104_364.g.p≤(k:ℤ) := by simp [lane104_364];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 30) :
    Win n k (add45 z (-1,5)) (add45 z (-5,-2)) z := by
  have h : lane104_364∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_364 := by simp [room96,lane104_364];omega
  have A : 2*z.2+lane104_364.g.p≤(k:ℤ) := by simp [lane104_364];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 32) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (-1,5)) (add45 z (3,-1)) z := by
  have h : lane104_586∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_586 := by simp [room96,lane104_586];omega
  have A : 2*z.2+lane104_586.g.p≤(k:ℤ) := by simp [lane104_586];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 32) :
    Win n k (add45 z (-1,5)) (add45 z (3,-1)) z := by
  have h : lane104_586∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_586 := by simp [room96,lane104_586];omega
  have A : 2*z.2+lane104_586.g.p≤(k:ℤ) := by simp [lane104_586];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (-1,5)) (add45 z (4,-2)) z := by
  have h : lane104_298∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_298 := by simp [room96,lane104_298];omega
  have A : 2*z.2+lane104_298.g.p≤(k:ℤ) := by simp [lane104_298];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,5)) (add45 z (4,-2)) z := by
  have h : lane104_298∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_298 := by simp [room96,lane104_298];omega
  have A : 2*z.2+lane104_298.g.p≤(k:ℤ) := by simp [lane104_298];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 30) :
    Win n k (add45 z (-1,6)) (add45 z (-6,-1)) z := by
  have h : lane104_1040∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1040 := by simp [room96,lane104_1040];omega
  have A : 2*z.2+lane104_1040.g.p≤(k:ℤ) := by simp [lane104_1040];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 28) :
    Win n k (add45 z (-1,6)) (add45 z (-5,-1)) z := by
  have h : lane104_644∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_644 := by simp [room96,lane104_644];omega
  have A : 2*z.2+lane104_644.g.p≤(k:ℤ) := by simp [lane104_644];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 30) :
    Win n k (add45 z (-1,6)) (add45 z (-5,-1)) z := by
  have h : lane104_644∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_644 := by simp [room96,lane104_644];omega
  have A : 2*z.2+lane104_644.g.p≤(k:ℤ) := by simp [lane104_644];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 30) :
    Win n k (add45 z (-1,6)) (add45 z (-5,-1)) z := by
  have h : lane104_644∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_644 := by simp [room96,lane104_644];omega
  have A : 2*z.2+lane104_644.g.p≤(k:ℤ) := by simp [lane104_644];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 16 12 32) :
    Win n k (add45 z (-1,6)) (add45 z (-5,-1)) z := by
  have h : lane104_644∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_644 := by simp [room96,lane104_644];omega
  have A : 2*z.2+lane104_644.g.p≤(k:ℤ) := by simp [lane104_644];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 32) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_62 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_63 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 32) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_64 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_65 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_66 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 32) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_67 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_68 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 34) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_69 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 33) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_70 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 32) :
    Win n k (add45 z (-1,6)) (add45 z (4,-1)) z := by
  have h : lane104_44∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_44 := by simp [room96,lane104_44];omega
  have A : 2*z.2+lane104_44.g.p≤(k:ℤ) := by simp [lane104_44];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_71 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (-1,6)) (add45 z (4,-1)) z := by
  have h : lane104_44∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_44 := by simp [room96,lane104_44];omega
  have A : 2*z.2+lane104_44.g.p≤(k:ℤ) := by simp [lane104_44];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_72 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 10 10 24) :
    Win n k (add45 z (0,3)) (add45 z (-3,-4)) z := by
  have h : lane96_675∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_675 := by simp [room96,lane96_675];omega
  have A : 2*z.2+lane96_675.g.p≤(k:ℤ) := by simp [lane96_675];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_73 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 11 9 24) :
    Win n k (add45 z (0,3)) (add45 z (-3,-4)) z := by
  have h : lane96_675∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_675 := by simp [room96,lane96_675];omega
  have A : 2*z.2+lane96_675.g.p≤(k:ℤ) := by simp [lane96_675];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_74 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 26) :
    Win n k (add45 z (0,3)) (add45 z (-3,-4)) z := by
  have h : lane96_675∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_675 := by simp [room96,lane96_675];omega
  have A : 2*z.2+lane96_675.g.p≤(k:ℤ) := by simp [lane96_675];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_75 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 26) :
    Win n k (add45 z (0,4)) (add45 z (-1,-3)) z := by
  have h : lane104_931∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_931 := by simp [room96,lane104_931];omega
  have A : 2*z.2+lane104_931.g.p≤(k:ℤ) := by simp [lane104_931];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_76 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (0,4)) (add45 z (-1,-3)) z := by
  have h : lane104_931∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_931 := by simp [room96,lane104_931];omega
  have A : 2*z.2+lane104_931.g.p≤(k:ℤ) := by simp [lane104_931];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_77 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (0,4)) (add45 z (3,-2)) z := by
  have h : lane96_318∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_318 := by simp [room96,lane96_318];omega
  have A : 2*z.2+lane96_318.g.p≤(k:ℤ) := by simp [lane96_318];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_78 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (0,4)) (add45 z (3,-2)) z := by
  have h : lane96_318∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_318 := by simp [room96,lane96_318];omega
  have A : 2*z.2+lane96_318.g.p≤(k:ℤ) := by simp [lane96_318];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_79 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (0,4)) (add45 z (3,-2)) z := by
  have h : lane96_318∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_318 := by simp [room96,lane96_318];omega
  have A : 2*z.2+lane96_318.g.p≤(k:ℤ) := by simp [lane96_318];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_80 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (0,4)) (add45 z (4,-2)) z := by
  have h : lane104_374∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_374 := by simp [room96,lane104_374];omega
  have A : 2*z.2+lane104_374.g.p≤(k:ℤ) := by simp [lane104_374];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_81 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (0,4)) (add45 z (4,-2)) z := by
  have h : lane104_374∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_374 := by simp [room96,lane104_374];omega
  have A : 2*z.2+lane104_374.g.p≤(k:ℤ) := by simp [lane104_374];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_82 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (0,5)) (add45 z (-5,-2)) z := by
  have h : lane104_1031∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1031 := by simp [room96,lane104_1031];omega
  have A : 2*z.2+lane104_1031.g.p≤(k:ℤ) := by simp [lane104_1031];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_83 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 26) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_84 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_85 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 13 9 26) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_86 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_87 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 28) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_88 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 30) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_89 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 30) :
    Win n k (add45 z (0,5)) (add45 z (-4,-2)) z := by
  have h : lane104_193∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_193 := by simp [room96,lane104_193];omega
  have A : 2*z.2+lane104_193.g.p≤(k:ℤ) := by simp [lane104_193];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_90 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_91 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_92 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_93 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (0,5)) (add45 z (-1,-2)) z := by
  have h : lane104_15∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_15 := by simp [room96,lane104_15];omega
  have A : 2*z.2+lane104_15.g.p≤(k:ℤ) := by simp [lane104_15];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_94 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (0,5)) (add45 z (-1,-2)) z := by
  have h : lane104_15∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_15 := by simp [room96,lane104_15];omega
  have A : 2*z.2+lane104_15.g.p≤(k:ℤ) := by simp [lane104_15];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_95 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,5)) (add45 z (2,-1)) z := by
  have h : lane96_294∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_294 := by simp [room96,lane96_294];omega
  have A : 2*z.2+lane96_294.g.p≤(k:ℤ) := by simp [lane96_294];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_96 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_97 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_98 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_99 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_100 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,5)) (add45 z (3,-1)) z := by
  have h : lane96_166∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_166 := by simp [room96,lane96_166];omega
  have A : 2*z.2+lane96_166.g.p≤(k:ℤ) := by simp [lane96_166];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_101 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (0,5)) (add45 z (3,-1)) z := by
  have h : lane96_166∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_166 := by simp [room96,lane96_166];omega
  have A : 2*z.2+lane96_166.g.p≤(k:ℤ) := by simp [lane96_166];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_102 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (0,5)) (add45 z (3,-1)) z := by
  have h : lane96_166∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_166 := by simp [room96,lane96_166];omega
  have A : 2*z.2+lane96_166.g.p≤(k:ℤ) := by simp [lane96_166];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_103 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_104 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_105 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_106 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_107 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_108 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_109 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_110 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_111 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_112 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_113 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 32) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_114 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_115 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (0,5)) (add45 z (5,-2)) z := by
  have h : lane104_1030∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1030 := by simp [room96,lane104_1030];omega
  have A : 2*z.2+lane104_1030.g.p≤(k:ℤ) := by simp [lane104_1030];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_116 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_117 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 28) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_118 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 30) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_119 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 30) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_120 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 16 12 32) :
    Win n k (add45 z (0,6)) (add45 z (-4,-1)) z := by
  have h : lane104_153∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_153 := by simp [room96,lane104_153];omega
  have A : 2*z.2+lane104_153.g.p≤(k:ℤ) := by simp [lane104_153];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_121 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (0,6)) (add45 z (-3,-1)) z := by
  have h : lane104_23∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_23 := by simp [room96,lane104_23];omega
  have A : 2*z.2+lane104_23.g.p≤(k:ℤ) := by simp [lane104_23];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_122 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 30) :
    Win n k (add45 z (0,6)) (add45 z (-3,-1)) z := by
  have h : lane104_23∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_23 := by simp [room96,lane104_23];omega
  have A : 2*z.2+lane104_23.g.p≤(k:ℤ) := by simp [lane104_23];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_123 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 32) :
    Win n k (add45 z (0,6)) (add45 z (-3,-1)) z := by
  have h : lane104_23∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_23 := by simp [room96,lane104_23];omega
  have A : 2*z.2+lane104_23.g.p≤(k:ℤ) := by simp [lane104_23];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_124 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_125 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_126 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 32) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_127 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_128 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 10 18 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_129 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_130 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_131 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_132 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_133 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_134 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_135 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_136 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 12 18 34) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_137 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 10 10 24) :
    Win n k (add45 z (1,2)) (add45 z (-2,-5)) z := by
  have h : lane96_681∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_681 := by simp [room96,lane96_681];omega
  have A : 2*z.2+lane96_681.g.p≤(k:ℤ) := by simp [lane96_681];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_138 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 9 11 24) :
    Win n k (add45 z (1,3)) (add45 z (-2,-4)) z := by
  have h : lane96_727∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_727 := by simp [room96,lane96_727];omega
  have A : 2*z.2+lane96_727.g.p≤(k:ℤ) := by simp [lane96_727];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_139 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 10 10 24) :
    Win n k (add45 z (1,3)) (add45 z (-2,-4)) z := by
  have h : lane96_727∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_727 := by simp [room96,lane96_727];omega
  have A : 2*z.2+lane96_727.g.p≤(k:ℤ) := by simp [lane96_727];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_140 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 26) :
    Win n k (add45 z (1,3)) (add45 z (-2,-4)) z := by
  have h : lane96_727∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_727 := by simp [room96,lane96_727];omega
  have A : 2*z.2+lane96_727.g.p≤(k:ℤ) := by simp [lane96_727];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_141 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 26) :
    Win n k (add45 z (1,3)) (add45 z (-2,-4)) z := by
  have h : lane96_727∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_727 := by simp [room96,lane96_727];omega
  have A : 2*z.2+lane96_727.g.p≤(k:ℤ) := by simp [lane96_727];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_142 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 26) :
    Win n k (add45 z (1,4)) (add45 z (-2,-3)) z := by
  have h : lane96_679∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_679 := by simp [room96,lane96_679];omega
  have A : 2*z.2+lane96_679.g.p≤(k:ℤ) := by simp [lane96_679];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_143 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 26) :
    Win n k (add45 z (1,4)) (add45 z (-2,-3)) z := by
  have h : lane96_679∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_679 := by simp [room96,lane96_679];omega
  have A : 2*z.2+lane96_679.g.p≤(k:ℤ) := by simp [lane96_679];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_144 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (1,4)) (add45 z (-2,-3)) z := by
  have h : lane96_679∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_679 := by simp [room96,lane96_679];omega
  have A : 2*z.2+lane96_679.g.p≤(k:ℤ) := by simp [lane96_679];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_145 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (1,4)) (add45 z (-2,-3)) z := by
  have h : lane96_679∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_679 := by simp [room96,lane96_679];omega
  have A : 2*z.2+lane96_679.g.p≤(k:ℤ) := by simp [lane96_679];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_146 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (1,4)) (add45 z (3,-2)) z := by
  have h : lane96_399∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_399 := by simp [room96,lane96_399];omega
  have A : 2*z.2+lane96_399.g.p≤(k:ℤ) := by simp [lane96_399];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_147 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (1,4)) (add45 z (4,-2)) z := by
  have h : lane96_383∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_383 := by simp [room96,lane96_383];omega
  have A : 2*z.2+lane96_383.g.p≤(k:ℤ) := by simp [lane96_383];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_148 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (1,4)) (add45 z (4,-2)) z := by
  have h : lane96_383∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_383 := by simp [room96,lane96_383];omega
  have A : 2*z.2+lane96_383.g.p≤(k:ℤ) := by simp [lane96_383];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_149 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (1,4)) (add45 z (4,-2)) z := by
  have h : lane96_383∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_383 := by simp [room96,lane96_383];omega
  have A : 2*z.2+lane96_383.g.p≤(k:ℤ) := by simp [lane96_383];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_150 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 8 16 28) :
    Win n k (add45 z (1,4)) (add45 z (5,-2)) z := by
  have h : lane104_155∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_155 := by simp [room96,lane104_155];omega
  have A : 2*z.2+lane104_155.g.p≤(k:ℤ) := by simp [lane104_155];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_151 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (1,4)) (add45 z (5,-2)) z := by
  have h : lane104_155∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_155 := by simp [room96,lane104_155];omega
  have A : 2*z.2+lane104_155.g.p≤(k:ℤ) := by simp [lane104_155];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_152 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 26) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_153 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 26) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_154 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_155 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_156 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 26) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_157 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_158 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 26) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_159 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_160 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_161 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_162 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 30) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_163 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,5)) (add45 z (3,-1)) z := by
  have h : lane96_393∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_393 := by simp [room96,lane96_393];omega
  have A : 2*z.2+lane96_393.g.p≤(k:ℤ) := by simp [lane96_393];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_164 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 8 16 28) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_165 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_166 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_167 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_168 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_169 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_170 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_171 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_172 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_173 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 10 18 32) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_174 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_175 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-1)) z := by
  have h : lane104_47∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_47 := by simp [room96,lane104_47];omega
  have A : 2*z.2+lane104_47.g.p≤(k:ℤ) := by simp [lane104_47];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_176 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 32) :
    Win n k (add45 z (1,5)) (add45 z (5,-1)) z := by
  have h : lane104_47∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_47 := by simp [room96,lane104_47];omega
  have A : 2*z.2+lane104_47.g.p≤(k:ℤ) := by simp [lane104_47];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_177 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (1,5)) (add45 z (6,-2)) z := by
  have h : lane104_1043∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1043 := by simp [room96,lane104_1043];omega
  have A : 2*z.2+lane104_1043.g.p≤(k:ℤ) := by simp [lane104_1043];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_178 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_179 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 28) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_180 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_181 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_182 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_183 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_184 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_185 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 32) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_186 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (1,6)) (add45 z (-2,-1)) z := by
  have h : lane104_733∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_733 := by simp [room96,lane104_733];omega
  have A : 2*z.2+lane104_733.g.p≤(k:ℤ) := by simp [lane104_733];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_187 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 32) :
    Win n k (add45 z (1,6)) (add45 z (-2,-1)) z := by
  have h : lane104_733∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_733 := by simp [room96,lane104_733];omega
  have A : 2*z.2+lane104_733.g.p≤(k:ℤ) := by simp [lane104_733];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_188 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_189 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_190 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_191 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_192 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 10 18 32) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_193 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_194 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_195 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 32) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_196 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_197 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 11 19 34) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_198 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_199 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (1,6)) (add45 z (6,-1)) z := by
  have h : lane104_1041∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1041 := by simp [room96,lane104_1041];omega
  have A : 2*z.2+lane104_1041.g.p≤(k:ℤ) := by simp [lane104_1041];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_200 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 9 11 24) :
    Win n k (add45 z (2,2)) (add45 z (-1,-5)) z := by
  have h : lane96_687∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_687 := by simp [room96,lane96_687];omega
  have A : 2*z.2+lane96_687.g.p≤(k:ℤ) := by simp [lane96_687];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_201 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 8 12 24) :
    Win n k (add45 z (2,3)) (add45 z (-1,-4)) z := by
  have h : lane96_685∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_685 := by simp [room96,lane96_685];omega
  have A : 2*z.2+lane96_685.g.p≤(k:ℤ) := by simp [lane96_685];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_202 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 14 9 11 24) :
    Win n k (add45 z (2,3)) (add45 z (-1,-4)) z := by
  have h : lane96_685∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_685 := by simp [room96,lane96_685];omega
  have A : 2*z.2+lane96_685.g.p≤(k:ℤ) := by simp [lane96_685];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_203 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 26) :
    Win n k (add45 z (2,3)) (add45 z (-1,-4)) z := by
  have h : lane96_685∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_685 := by simp [room96,lane96_685];omega
  have A : 2*z.2+lane96_685.g.p≤(k:ℤ) := by simp [lane96_685];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_204 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 26) :
    Win n k (add45 z (2,4)) (add45 z (-2,-3)) z := by
  have h : lane104_989∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_989 := by simp [room96,lane104_989];omega
  have A : 2*z.2+lane104_989.g.p≤(k:ℤ) := by simp [lane104_989];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_205 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 26) :
    Win n k (add45 z (2,4)) (add45 z (-2,-3)) z := by
  have h : lane104_989∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_989 := by simp [room96,lane104_989];omega
  have A : 2*z.2+lane104_989.g.p≤(k:ℤ) := by simp [lane104_989];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_206 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 26) :
    Win n k (add45 z (2,4)) (add45 z (-2,-3)) z := by
  have h : lane104_989∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_989 := by simp [room96,lane104_989];omega
  have A : 2*z.2+lane104_989.g.p≤(k:ℤ) := by simp [lane104_989];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_207 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 26) :
    Win n k (add45 z (2,4)) (add45 z (-1,-3)) z := by
  have h : lane96_683∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_683 := by simp [room96,lane96_683];omega
  have A : 2*z.2+lane96_683.g.p≤(k:ℤ) := by simp [lane96_683];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_208 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 26) :
    Win n k (add45 z (2,4)) (add45 z (-1,-3)) z := by
  have h : lane96_683∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_683 := by simp [room96,lane96_683];omega
  have A : 2*z.2+lane96_683.g.p≤(k:ℤ) := by simp [lane96_683];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_209 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (2,4)) (add45 z (-1,-3)) z := by
  have h : lane96_683∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_683 := by simp [room96,lane96_683];omega
  have A : 2*z.2+lane96_683.g.p≤(k:ℤ) := by simp [lane96_683];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_210 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (2,4)) (add45 z (-1,-3)) z := by
  have h : lane96_683∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_683 := by simp [room96,lane96_683];omega
  have A : 2*z.2+lane96_683.g.p≤(k:ℤ) := by simp [lane96_683];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_211 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 7 15 26) :
    Win n k (add45 z (2,4)) (add45 z (1,-3)) z := by
  have h : lane104_935∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_935 := by simp [room96,lane104_935];omega
  have A : 2*z.2+lane104_935.g.p≤(k:ℤ) := by simp [lane104_935];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_212 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (2,4)) (add45 z (1,-3)) z := by
  have h : lane104_935∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_935 := by simp [room96,lane104_935];omega
  have A : 2*z.2+lane104_935.g.p≤(k:ℤ) := by simp [lane104_935];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_213 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 27) :
    Win n k (add45 z (2,4)) (add45 z (4,-2)) z := by
  have h : lane104_1115∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1115 := by simp [room96,lane104_1115];omega
  have A : 2*z.2+lane104_1115.g.p≤(k:ℤ) := by simp [lane104_1115];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_214 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 27) :
    Win n k (add45 z (2,4)) (add45 z (5,-2)) z := by
  have h : lane96_439∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_439 := by simp [room96,lane96_439];omega
  have A : 2*z.2+lane96_439.g.p≤(k:ℤ) := by simp [lane96_439];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_215 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 8 16 28) :
    Win n k (add45 z (2,4)) (add45 z (5,-2)) z := by
  have h : lane96_439∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_439 := by simp [room96,lane96_439];omega
  have A : 2*z.2+lane96_439.g.p≤(k:ℤ) := by simp [lane96_439];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_216 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (2,4)) (add45 z (5,-2)) z := by
  have h : lane96_439∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_439 := by simp [room96,lane96_439];omega
  have A : 2*z.2+lane96_439.g.p≤(k:ℤ) := by simp [lane96_439];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_217 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 26) :
    Win n k (add45 z (2,5)) (add45 z (-3,-2)) z := by
  have h : lane104_369∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_369 := by simp [room96,lane104_369];omega
  have A : 2*z.2+lane104_369.g.p≤(k:ℤ) := by simp [lane104_369];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_218 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 26) :
    Win n k (add45 z (2,5)) (add45 z (-3,-2)) z := by
  have h : lane104_369∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_369 := by simp [room96,lane104_369];omega
  have A : 2*z.2+lane104_369.g.p≤(k:ℤ) := by simp [lane104_369];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_219 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (2,5)) (add45 z (-1,-2)) z := by
  have h : lane96_729∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_729 := by simp [room96,lane96_729];omega
  have A : 2*z.2+lane96_729.g.p≤(k:ℤ) := by simp [lane96_729];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_220 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (2,5)) (add45 z (-1,-2)) z := by
  have h : lane96_729∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_729 := by simp [room96,lane96_729];omega
  have A : 2*z.2+lane96_729.g.p≤(k:ℤ) := by simp [lane96_729];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_221 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (2,5)) (add45 z (-1,-2)) z := by
  have h : lane96_729∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_729 := by simp [room96,lane96_729];omega
  have A : 2*z.2+lane96_729.g.p≤(k:ℤ) := by simp [lane96_729];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_222 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 8 16 28) :
    Win n k (add45 z (2,5)) (add45 z (1,-2)) z := by
  have h : lane104_933∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_933 := by simp [room96,lane104_933];omega
  have A : 2*z.2+lane104_933.g.p≤(k:ℤ) := by simp [lane104_933];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_223 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (2,5)) (add45 z (1,-2)) z := by
  have h : lane104_933∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_933 := by simp [room96,lane104_933];omega
  have A : 2*z.2+lane104_933.g.p≤(k:ℤ) := by simp [lane104_933];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_224 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (2,5)) (add45 z (4,-1)) z := by
  have h : lane104_1113∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1113 := by simp [room96,lane104_1113];omega
  have A : 2*z.2+lane104_1113.g.p≤(k:ℤ) := by simp [lane104_1113];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_225 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (2,5)) (add45 z (5,-1)) z := by
  have h : lane96_417∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_417 := by simp [room96,lane96_417];omega
  have A : 2*z.2+lane96_417.g.p≤(k:ℤ) := by simp [lane96_417];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_226 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (2,5)) (add45 z (5,-1)) z := by
  have h : lane96_417∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_417 := by simp [room96,lane96_417];omega
  have A : 2*z.2+lane96_417.g.p≤(k:ℤ) := by simp [lane96_417];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_227 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (2,5)) (add45 z (5,-1)) z := by
  have h : lane96_417∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_417 := by simp [room96,lane96_417];omega
  have A : 2*z.2+lane96_417.g.p≤(k:ℤ) := by simp [lane96_417];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_228 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 27) :
    Win n k (add45 z (2,5)) (add45 z (6,-2)) z := by
  have h : lane104_655∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_655 := by simp [room96,lane104_655];omega
  have A : 2*z.2+lane104_655.g.p≤(k:ℤ) := by simp [lane104_655];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_229 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 8 16 28) :
    Win n k (add45 z (2,5)) (add45 z (6,-2)) z := by
  have h : lane104_655∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_655 := by simp [room96,lane104_655];omega
  have A : 2*z.2+lane104_655.g.p≤(k:ℤ) := by simp [lane104_655];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_230 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (2,5)) (add45 z (6,-2)) z := by
  have h : lane104_655∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_655 := by simp [room96,lane104_655];omega
  have A : 2*z.2+lane104_655.g.p≤(k:ℤ) := by simp [lane104_655];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_231 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (2,5)) (add45 z (6,-2)) z := by
  have h : lane104_655∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_655 := by simp [room96,lane104_655];omega
  have A : 2*z.2+lane104_655.g.p≤(k:ℤ) := by simp [lane104_655];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_232 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (2,5)) (add45 z (6,-2)) z := by
  have h : lane104_655∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_655 := by simp [room96,lane104_655];omega
  have A : 2*z.2+lane104_655.g.p≤(k:ℤ) := by simp [lane104_655];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_233 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 30) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_234 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 30) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_235 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 28) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_236 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 30) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_237 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 30) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_238 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 32) :
    Win n k (add45 z (2,6)) (add45 z (-2,-1)) z := by
  have h : lane104_647∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_647 := by simp [room96,lane104_647];omega
  have A : 2*z.2+lane104_647.g.p≤(k:ℤ) := by simp [lane104_647];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_239 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (2,6)) (add45 z (6,-1)) z := by
  have h : lane104_367∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_367 := by simp [room96,lane104_367];omega
  have A : 2*z.2+lane104_367.g.p≤(k:ℤ) := by simp [lane104_367];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_240 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 9 17 30) :
    Win n k (add45 z (2,6)) (add45 z (6,-1)) z := by
  have h : lane104_367∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_367 := by simp [room96,lane104_367];omega
  have A : 2*z.2+lane104_367.g.p≤(k:ℤ) := by simp [lane104_367];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_241 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (2,6)) (add45 z (6,-1)) z := by
  have h : lane104_367∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_367 := by simp [room96,lane104_367];omega
  have A : 2*z.2+lane104_367.g.p≤(k:ℤ) := by simp [lane104_367];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_242 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (2,6)) (add45 z (6,-1)) z := by
  have h : lane104_367∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_367 := by simp [room96,lane104_367];omega
  have A : 2*z.2+lane104_367.g.p≤(k:ℤ) := by simp [lane104_367];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_243 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 10 18 32) :
    Win n k (add45 z (2,6)) (add45 z (6,-1)) z := by
  have h : lane104_367∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_367 := by simp [room96,lane104_367];omega
  have A : 2*z.2+lane104_367.g.p≤(k:ℤ) := by simp [lane104_367];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_244 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 7 15 26) :
    Win n k (add45 z (3,4)) (add45 z (-1,-3)) z := by
  have h : lane104_991∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_991 := by simp [room96,lane104_991];omega
  have A : 2*z.2+lane104_991.g.p≤(k:ℤ) := by simp [lane104_991];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_245 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 26) :
    Win n k (add45 z (3,4)) (add45 z (-1,-3)) z := by
  have h : lane104_991∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_991 := by simp [room96,lane104_991];omega
  have A : 2*z.2+lane104_991.g.p≤(k:ℤ) := by simp [lane104_991];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_246 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 26) :
    Win n k (add45 z (3,4)) (add45 z (-1,-3)) z := by
  have h : lane104_991∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_991 := by simp [room96,lane104_991];omega
  have A : 2*z.2+lane104_991.g.p≤(k:ℤ) := by simp [lane104_991];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_247 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 8 16 28) :
    Win n k (add45 z (3,5)) (add45 z (-1,-2)) z := by
  have h : lane104_709∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_709 := by simp [room96,lane104_709];omega
  have A : 2*z.2+lane104_709.g.p≤(k:ℤ) := by simp [lane104_709];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_248 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 28) :
    Win n k (add45 z (3,5)) (add45 z (-1,-2)) z := by
  have h : lane104_709∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_709 := by simp [room96,lane104_709];omega
  have A : 2*z.2+lane104_709.g.p≤(k:ℤ) := by simp [lane104_709];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_249 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 28) :
    Win n k (add45 z (3,6)) (add45 z (-2,-1)) z := by
  have h : lane104_687∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_687 := by simp [room96,lane104_687];omega
  have A : 2*z.2+lane104_687.g.p≤(k:ℤ) := by simp [lane104_687];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_250 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 28) :
    Win n k (add45 z (3,6)) (add45 z (-2,-1)) z := by
  have h : lane104_687∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_687 := by simp [room96,lane104_687];omega
  have A : 2*z.2+lane104_687.g.p≤(k:ℤ) := by simp [lane104_687];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_251 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_252 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 29) :
    Win n k (add45 z (-3,4)) (add45 z (1,-3)) z := by
  have h : lane104_990∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_990 := by simp [room96,lane104_990];omega
  have A : 2*z.2+lane104_990.g.p≤(k:ℤ) := by simp [lane104_990];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_253 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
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
      have M := lipNode107_7_1 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_14 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_25 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_254 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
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
      have M := lipNode107_7_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_15 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_28 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_255 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-3,6)) (add45 z (2,-1)) z := by
  have h : lane104_686∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_686 := by simp [room96,lane104_686];omega
  have A : 2*z.2+lane104_686.g.p≤(k:ℤ) := by simp [lane104_686];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_256 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 35) :
    Win n k (add45 z (-3,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,7)) (q:=(2,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_68 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_8 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_257 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-2,3)) (add45 z (1,-5)) z := by
  have h : lane96_694∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_694 := by simp [room96,lane96_694];omega
  have A : 2*z.2+lane96_694.g.p≤(k:ℤ) := by simp [lane96_694];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_258 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (-2,3)) (add45 z (1,-4)) z := by
  have h : lane96_684∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_684 := by simp [room96,lane96_684];omega
  have A : 2*z.2+lane96_684.g.p≤(k:ℤ) := by simp [lane96_684];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_259 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-2,4)) (add45 z (1,-3)) z := by
  have h : lane96_682∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_682 := by simp [room96,lane96_682];omega
  have A : 2*z.2+lane96_682.g.p≤(k:ℤ) := by simp [lane96_682];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_260 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-2,4)) (add45 z (1,-3)) z := by
  have h : lane96_682∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_682 := by simp [room96,lane96_682];omega
  have A : 2*z.2+lane96_682.g.p≤(k:ℤ) := by simp [lane96_682];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_261 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 29) :
    Win n k (add45 z (-2,4)) (add45 z (1,-3)) z := by
  have h : lane96_682∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_682 := by simp [room96,lane96_682];omega
  have A : 2*z.2+lane96_682.g.p≤(k:ℤ) := by simp [lane96_682];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_262 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_263 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-2,4)) (add45 z (2,-3)) z := by
  have h : lane104_988∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_988 := by simp [room96,lane104_988];omega
  have A : 2*z.2+lane104_988.g.p≤(k:ℤ) := by simp [lane104_988];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_264 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-2,5)) (add45 z (1,-3)) z := by
  have h : lane96_690∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_690 := by simp [room96,lane96_690];omega
  have A : 2*z.2+lane96_690.g.p≤(k:ℤ) := by simp [lane96_690];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_265 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-2,5)) (add45 z (1,-3)) z := by
  have h : lane96_690∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_690 := by simp [room96,lane96_690];omega
  have A : 2*z.2+lane96_690.g.p≤(k:ℤ) := by simp [lane96_690];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_266 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_267 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_268 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-2,5)) (add45 z (3,-2)) z := by
  have h : lane104_368∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_368 := by simp [room96,lane104_368];omega
  have A : 2*z.2+lane104_368.g.p≤(k:ℤ) := by simp [lane104_368];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_269 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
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
      have M := lipNode107_7_0 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_13 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_24 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_270 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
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
      have M := lipNode107_7_1 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_14 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_25 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_271 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_272 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_273 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (-2,6)) (add45 z (2,-1)) z := by
  have h : lane104_646∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_646 := by simp [room96,lane104_646];omega
  have A : 2*z.2+lane104_646.g.p≤(k:ℤ) := by simp [lane104_646];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_274 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
    Win n k (add45 z (-2,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(3,-2))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_59 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_3 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_38 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_275 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-2,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,7)) (q:=(2,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_67 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_7 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_46 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_276 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 35) :
    Win n k (add45 z (-2,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,7)) (q:=(2,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_68 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_8 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_277 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (-1,3)) (add45 z (2,-5)) z := by
  have h : lane96_688∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_688 := by simp [room96,lane96_688];omega
  have A : 2*z.2+lane96_688.g.p≤(k:ℤ) := by simp [lane96_688];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_278 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-1,3)) (add45 z (2,-4)) z := by
  have h : lane96_726∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_726 := by simp [room96,lane96_726];omega
  have A : 2*z.2+lane96_726.g.p≤(k:ℤ) := by simp [lane96_726];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_279 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-1,4)) (add45 z (-1,-3)) z := by
  have h : lane96_622∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_622 := by simp [room96,lane96_622];omega
  have A : 2*z.2+lane96_622.g.p≤(k:ℤ) := by simp [lane96_622];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_280 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-1,4)) (add45 z (1,-3)) z := by
  have h : lane96_668∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_668 := by simp [room96,lane96_668];omega
  have A : 2*z.2+lane96_668.g.p≤(k:ℤ) := by simp [lane96_668];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_281 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (-1,4)) (add45 z (1,-3)) z := by
  have h : lane96_668∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_668 := by simp [room96,lane96_668];omega
  have A : 2*z.2+lane96_668.g.p≤(k:ℤ) := by simp [lane96_668];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_282 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (-1,4)) (add45 z (2,-4)) z := by
  have h : lane96_672∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_672 := by simp [room96,lane96_672];omega
  have A : 2*z.2+lane96_672.g.p≤(k:ℤ) := by simp [lane96_672];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_283 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (-1,4)) (add45 z (2,-3)) z := by
  have h : lane96_678∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_678 := by simp [room96,lane96_678];omega
  have A : 2*z.2+lane96_678.g.p≤(k:ℤ) := by simp [lane96_678];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_284 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-1,4)) (add45 z (2,-3)) z := by
  have h : lane96_678∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_678 := by simp [room96,lane96_678];omega
  have A : 2*z.2+lane96_678.g.p≤(k:ℤ) := by simp [lane96_678];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_285 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-1,4)) (add45 z (2,-3)) z := by
  have h : lane96_678∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_678 := by simp [room96,lane96_678];omega
  have A : 2*z.2+lane96_678.g.p≤(k:ℤ) := by simp [lane96_678];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_286 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-1,5)) (add45 z (-1,-2)) z := by
  have h : lane96_192∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_192 := by simp [room96,lane96_192];omega
  have A : 2*z.2+lane96_192.g.p≤(k:ℤ) := by simp [lane96_192];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_287 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-1,5)) (add45 z (2,-3)) z := by
  have h : lane96_650∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_650 := by simp [room96,lane96_650];omega
  have A : 2*z.2+lane96_650.g.p≤(k:ℤ) := by simp [lane96_650];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_288 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,5)) (add45 z (2,-3)) z := by
  have h : lane96_650∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_650 := by simp [room96,lane96_650];omega
  have A : 2*z.2+lane96_650.g.p≤(k:ℤ) := by simp [lane96_650];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_289 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_290 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_291 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_292 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_293 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_294 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_295 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (-1,5)) (add45 z (4,-2)) z := by
  have h : lane104_298∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_298 := by simp [room96,lane104_298];omega
  have A : 2*z.2+lane104_298.g.p≤(k:ℤ) := by simp [lane104_298];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_296 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-1,6)) (add45 z (-4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(-4,-2))
      (u:=(-1,6)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_23 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_116 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_34 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_16 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_84 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_297 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (-1,6)) (add45 z (2,-1)) z := by
  have h : lane104_732∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_732 := by simp [room96,lane104_732];omega
  have A : 2*z.2+lane104_732.g.p≤(k:ℤ) := by simp [lane104_732];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_298 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (-1,6)) (add45 z (2,-1)) z := by
  have h : lane104_732∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_732 := by simp [room96,lane104_732];omega
  have A : 2*z.2+lane104_732.g.p≤(k:ℤ) := by simp [lane104_732];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_299 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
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
      have M := lipNode107_7_124 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_17 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_96 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_300 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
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
      have M := lipNode107_7_125 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_18 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_97 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_301 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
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
      have M := lipNode107_7_126 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_19 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_98 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_302 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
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
      have M := lipNode107_7_127 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_20 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_99 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_303 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_304 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_305 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_306 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_307 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (-1,6)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(4,-2))
      (u:=(-1,6)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_24 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_128 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_38 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_104 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_308 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (-1,6)) (add45 z (4,-1)) z := by
  have h : lane104_44∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_44 := by simp [room96,lane104_44];omega
  have A : 2*z.2+lane104_44.g.p≤(k:ℤ) := by simp [lane104_44];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_309 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (-1,7)) (add45 z (-4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(-4,-1))
      (u:=(0,6)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_57 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_185 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_88 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_36 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_161 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_310 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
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
      have M := lipNode107_7_62 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_4 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_41 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_311 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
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
      have M := lipNode107_7_63 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_5 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_42 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_312 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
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
      have M := lipNode107_7_65 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_6 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_44 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_313 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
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
      have M := lipNode107_7_67 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_7 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_46 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_314 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 35) :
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
      have M := lipNode107_7_68 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_8 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_315 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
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
      have M := lipNode107_7_9 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,6)=(-2,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_70 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_21 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_51 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_316 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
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
      have M := lipNode107_7_10 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,6)=(-2,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_71 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_22 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_52 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_317 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 12 18 35) :
    Win n k (add45 z (-1,7)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(4,-1))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_68 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_197 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_113 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_173 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_318 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (0,3)) (add45 z (3,-4)) z := by
  have h : lane96_674∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_674 := by simp [room96,lane96_674];omega
  have A : 2*z.2+lane96_674.g.p≤(k:ℤ) := by simp [lane96_674];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_319 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (0,4)) (add45 z (2,-3)) z := by
  have h : lane96_462∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_462 := by simp [room96,lane96_462];omega
  have A : 2*z.2+lane96_462.g.p≤(k:ℤ) := by simp [lane96_462];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_320 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (0,4)) (add45 z (2,-3)) z := by
  have h : lane96_462∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_462 := by simp [room96,lane96_462];omega
  have A : 2*z.2+lane96_462.g.p≤(k:ℤ) := by simp [lane96_462];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_321 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_322 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_323 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_324 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 13 9 27) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_325 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_326 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_327 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_328 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_329 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_330 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (0,5)) (add45 z (4,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,5)) (q:=(4,-3))
      (u:=(0,5)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,5) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_163 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,5)=(0,5) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_29 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,4)=(0,5) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_146 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,4)=(0,5) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_331 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_332 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_333 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_334 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_335 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_336 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (0,5)) (add45 z (4,-2)) z := by
  have h : lane104_192∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_192 := by simp [room96,lane104_192];omega
  have A : 2*z.2+lane104_192.g.p≤(k:ℤ) := by simp [lane104_192];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_337 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (0,6)) (add45 z (-4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-4,-2))
      (u:=(0,6)) (v:=(-5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_53 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-6,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_180 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-4,-1)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_82 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-5,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_32 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-6,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_154 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-4,-2)=(-5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_338 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (0,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-3,-2))
      (u:=(0,6)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_54 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_182 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_83 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_33 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_156 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_339 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (0,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-3,-2))
      (u:=(0,6)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_55 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_183 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_84 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_34 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_157 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_340 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (0,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(-3,-2))
      (u:=(0,6)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_56 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_184 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_86 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_35 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_159 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_341 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (0,6)) (add45 z (-3,-1)) z := by
  have h : lane104_23∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_23 := by simp [room96,lane104_23];omega
  have A : 2*z.2+lane104_23.g.p≤(k:ℤ) := by simp [lane104_23];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_342 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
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
      have M := lipNode107_7_101 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,5)=(-1,5) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_11 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,4)=(-1,5) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_78 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_343 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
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
      have M := lipNode107_7_102 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,5)=(-1,5) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_12 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,4)=(-1,5) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_79 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_344 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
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
      have M := lipNode107_7_58 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_188 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_103 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_37 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_164 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_345 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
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
      have M := lipNode107_7_60 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_189 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_105 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_39 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_165 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_346 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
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
      have M := lipNode107_7_61 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_190 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_106 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_40 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_166 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_347 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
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
      have M := lipNode107_7_64 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_193 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_109 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_43 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_169 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_348 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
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
      have M := lipNode107_7_65 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_194 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_110 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_44 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_170 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_349 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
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
      have M := lipNode107_7_66 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_195 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_111 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_45 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_171 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_350 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_351 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_352 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(4,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_62 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_191 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_107 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_41 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_167 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_353 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
    Win n k (add45 z (0,6)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(4,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_63 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_192 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_108 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_42 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_168 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_354 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (0,6)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(4,-2))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_65 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_194 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_110 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_44 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_170 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_355 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_356 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_357 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
    Win n k (add45 z (0,6)) (add45 z (4,-1)) z := by
  have h : lane104_152∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_152 := by simp [room96,lane104_152];omega
  have A : 2*z.2+lane104_152.g.p≤(k:ℤ) := by simp [lane104_152];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_358 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (0,7)) (add45 z (-4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(-4,-1))
      (u:=(0,6)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_57 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_185 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_88 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_36 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_161 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_359 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (0,7)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(-3,-1))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_119 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_237 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_160 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_87 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_360 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 33) :
    Win n k (add45 z (0,7)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(-3,-1))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_120 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_238 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_162 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_89 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_361 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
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
      have M := lipNode107_7_24 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_128 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_38 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_104 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_362 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 33) :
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
      have M := lipNode107_7_25 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_131 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_42 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_108 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_363 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 34) :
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
      have M := lipNode107_7_26 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_135 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_46 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_112 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_364 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 35) :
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
      have M := lipNode107_7_27 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_136 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_113 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_365 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (0,7)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(4,-1))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_67 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_196 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_112 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_46 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_172 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_366 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 12 18 35) :
    Win n k (add45 z (0,7)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(4,-1))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_68 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_197 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_113 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_173 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_367 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 34) :
    Win n k (add45 z (0,7)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(4,-1))
      (u:=(0,6)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_69 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_198 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_114 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_48 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_174 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_368 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (1,4)) (add45 z (-2,-4)) z := by
  have h : lane96_673∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_673 := by simp [room96,lane96_673];omega
  have A : 2*z.2+lane96_673.g.p≤(k:ℤ) := by simp [lane96_673];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_369 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (1,4)) (add45 z (1,-3)) z := by
  have h : lane96_623∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_623 := by simp [room96,lane96_623];omega
  have A : 2*z.2+lane96_623.g.p≤(k:ℤ) := by simp [lane96_623];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_370 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (1,5)) (add45 z (-4,-2)) z := by
  have h : lane104_299∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_299 := by simp [room96,lane104_299];omega
  have A : 2*z.2+lane104_299.g.p≤(k:ℤ) := by simp [lane104_299];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_371 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 12 10 27) :
    Win n k (add45 z (1,5)) (add45 z (-3,-2)) z := by
  have h : lane104_533∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_533 := by simp [room96,lane104_533];omega
  have A : 2*z.2+lane104_533.g.p≤(k:ℤ) := by simp [lane104_533];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_372 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (1,5)) (add45 z (-2,-3)) z := by
  have h : lane96_651∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_651 := by simp [room96,lane96_651];omega
  have A : 2*z.2+lane96_651.g.p≤(k:ℤ) := by simp [lane96_651];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_373 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (1,5)) (add45 z (-2,-3)) z := by
  have h : lane96_651∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_651 := by simp [room96,lane96_651];omega
  have A : 2*z.2+lane96_651.g.p≤(k:ℤ) := by simp [lane96_651];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_374 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (1,5)) (add45 z (-2,-3)) z := by
  have h : lane96_651∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_651 := by simp [room96,lane96_651];omega
  have A : 2*z.2+lane96_651.g.p≤(k:ℤ) := by simp [lane96_651];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_375 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (1,5)) (add45 z (-2,-3)) z := by
  have h : lane96_651∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_651 := by simp [room96,lane96_651];omega
  have A : 2*z.2+lane96_651.g.p≤(k:ℤ) := by simp [lane96_651];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_376 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,5)) (add45 z (1,-2)) z := by
  have h : lane96_193∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_193 := by simp [room96,lane96_193];omega
  have A : 2*z.2+lane96_193.g.p≤(k:ℤ) := by simp [lane96_193];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_377 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,5)) (add45 z (3,-2)) z := by
  have h : lane96_653∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_653 := by simp [room96,lane96_653];omega
  have A : 2*z.2+lane96_653.g.p≤(k:ℤ) := by simp [lane96_653];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_378 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (1,5)) (add45 z (3,-2)) z := by
  have h : lane96_653∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_653 := by simp [room96,lane96_653];omega
  have A : 2*z.2+lane96_653.g.p≤(k:ℤ) := by simp [lane96_653];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_379 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (1,5)) (add45 z (4,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,5)) (q:=(4,-3))
      (u:=(1,5)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,5) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_100 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_225 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_147 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_77 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_214 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_380 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
    Win n k (add45 z (1,5)) (add45 z (4,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,5)) (q:=(4,-3))
      (u:=(1,5)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,5) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_101 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_226 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_148 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_78 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_215 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_381 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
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
      have M := lipNode107_7_93 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (-1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_222 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_75 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (-1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_211 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_382 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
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
      have M := lipNode107_7_94 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (-1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_223 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_76 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (-1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_212 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_383 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (1,5)) (add45 z (5,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,5)) (q:=(5,-3))
      (u:=(1,5)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,5) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_95 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_224 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_146 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_213 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_384 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 27) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_385 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_386 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_387 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (1,5)) (add45 z (5,-2)) z := by
  have h : lane104_365∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_365 := by simp [room96,lane104_365];omega
  have A : 2*z.2+lane104_365.g.p≤(k:ℤ) := by simp [lane104_365];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_388 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (1,6)) (add45 z (-4,-1)) z := by
  have h : lane104_45∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_45 := by simp [room96,lane104_45];omega
  have A : 2*z.2+lane104_45.g.p≤(k:ℤ) := by simp [lane104_45];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_389 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (1,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(-3,-2))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_117 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_235 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_158 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_85 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_390 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
    Win n k (add45 z (1,6)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(-3,-2))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_118 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_236 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_159 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_86 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_391 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 29) :
    Win n k (add45 z (1,6)) (add45 z (-3,-1)) z := by
  have h : lane104_465∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_465 := by simp [room96,lane104_465];omega
  have A : 2*z.2+lane104_465.g.p≤(k:ℤ) := by simp [lane104_465];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_392 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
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
      have M := lipNode107_7_129 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_239 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_165 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_105 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_228 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_393 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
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
      have M := lipNode107_7_130 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_240 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_166 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_106 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_229 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_394 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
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
      have M := lipNode107_7_132 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_241 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_169 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_109 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_230 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_395 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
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
      have M := lipNode107_7_133 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_242 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_170 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_110 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_231 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_396 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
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
      have M := lipNode107_7_134 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_243 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_171 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_111 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_232 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_397 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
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
      have M := lipNode107_7_49 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,5)=(0,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_175 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,5)=(0,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_80 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,4)=(0,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_30 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,4)=(0,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_150 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,4)=(0,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_398 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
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
      have M := lipNode107_7_50 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,5)=(0,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_176 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,5)=(0,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_81 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,4)=(0,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_31 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,4)=(0,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_151 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,4)=(0,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_399 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (1,6)) (add45 z (5,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(5,-2))
      (u:=(1,6)) (v:=(5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_133 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_242 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_170 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_110 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_231 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_400 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_401 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_402 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_403 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (1,6)) (add45 z (5,-1)) z := by
  have h : lane104_645∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_645 := by simp [room96,lane104_645];omega
  have A : 2*z.2+lane104_645.g.p≤(k:ℤ) := by simp [lane104_645];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_404 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 31) :
    Win n k (add45 z (1,7)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(-3,-1))
      (u:=(1,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_119 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_237 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_160 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_87 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_405 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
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
      have M := lipNode107_7_121 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_90 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_219 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_406 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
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
      have M := lipNode107_7_122 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_91 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_220 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_407 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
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
      have M := lipNode107_7_123 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_92 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_221 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_408 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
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
      have M := lipNode107_7_62 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_191 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_107 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_41 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_167 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_409 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 11 17 33) :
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
      have M := lipNode107_7_63 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_192 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_108 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_42 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_168 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_410 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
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
      have M := lipNode107_7_65 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_194 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_110 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_44 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_170 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_411 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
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
      have M := lipNode107_7_67 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_196 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_112 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_46 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_172 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_412 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 12 18 35) :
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
      have M := lipNode107_7_68 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_197 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_113 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_47 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_173 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_413 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (1,7)) (add45 z (5,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(5,-1))
      (u:=(0,6)) (v:=(5,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (5,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_71 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (4,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_199 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (6,-1)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_115 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (5,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_52 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (4,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_177 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (6,-2)=(5,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_414 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (2,4)) (add45 z (-1,-4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,4)) (q:=(-1,-4))
      (u:=(2,3)) (v:=(-1,-4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,3) (-1,-4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_141 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,3)=(2,3) := by decide
      have q : add45 (1,0) (-2,-4)=(-1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_200 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,2)=(2,3) := by decide
      have q : add45 (0,1) (-1,-5)=(-1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_210 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,4)=(2,3) := by decide
      have q : add45 (0,-1) (-1,-3)=(-1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_137 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,2)=(2,3) := by decide
      have q : add45 (1,1) (-2,-5)=(-1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_145 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,4)=(2,3) := by decide
      have q : add45 (1,-1) (-2,-3)=(-1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_415 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (2,5)) (add45 z (-3,-2)) z := by
  have h : lane104_369∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_369 := by simp [room96,lane104_369];omega
  have A : 2*z.2+lane104_369.g.p≤(k:ℤ) := by simp [lane104_369];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_416 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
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
      have M := lipNode107_7_207 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,4)=(1,4) := by decide
      have q : add45 (-1,0) (-1,-3)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_138 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,3)=(1,4) := by decide
      have q : add45 (0,1) (-2,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_72 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,3)=(1,4) := by decide
      have q : add45 (1,1) (-3,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_90 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,5)=(1,4) := by decide
      have q : add45 (1,-1) (-3,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_201 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,3)=(1,4) := by decide
      have q : add45 (-1,1) (-1,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_219 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,5)=(1,4) := by decide
      have q : add45 (-1,-1) (-1,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_417 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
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
      have M := lipNode107_7_208 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,4)=(1,4) := by decide
      have q : add45 (-1,0) (-1,-3)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_139 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,3)=(1,4) := by decide
      have q : add45 (0,1) (-2,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_73 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,3)=(1,4) := by decide
      have q : add45 (1,1) (-3,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_91 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,5)=(1,4) := by decide
      have q : add45 (1,-1) (-3,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_202 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,3)=(1,4) := by decide
      have q : add45 (-1,1) (-1,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_220 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,5)=(1,4) := by decide
      have q : add45 (-1,-1) (-1,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_418 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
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
      have M := lipNode107_7_209 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,4)=(1,4) := by decide
      have q : add45 (-1,0) (-1,-3)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_140 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,3)=(1,4) := by decide
      have q : add45 (0,1) (-2,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_74 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,3)=(1,4) := by decide
      have q : add45 (1,1) (-3,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_92 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,5)=(1,4) := by decide
      have q : add45 (1,-1) (-3,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_203 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,3)=(1,4) := by decide
      have q : add45 (-1,1) (-1,-4)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_221 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,5)=(1,4) := by decide
      have q : add45 (-1,-1) (-1,-2)=(-2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_419 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
    Win n k (add45 z (2,5)) (add45 z (-1,-3)) z := by
  have h : lane96_691∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_691 := by simp [room96,lane96_691];omega
  have A : 2*z.2+lane96_691.g.p≤(k:ℤ) := by simp [lane96_691];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_420 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (2,5)) (add45 z (-1,-3)) z := by
  have h : lane96_691∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_691 := by simp [room96,lane96_691];omega
  have A : 2*z.2+lane96_691.g.p≤(k:ℤ) := by simp [lane96_691];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_421 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (2,5)) (add45 z (-1,-3)) z := by
  have h : lane96_691∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_691 := by simp [room96,lane96_691];omega
  have A : 2*z.2+lane96_691.g.p≤(k:ℤ) := by simp [lane96_691];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_422 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (2,5)) (add45 z (-1,-2)) z := by
  have h : lane96_729∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_729 := by simp [room96,lane96_729];omega
  have A : 2*z.2+lane96_729.g.p≤(k:ℤ) := by simp [lane96_729];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_7_423 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 8 14 27) :
    Win n k (add45 z (2,5)) (add45 z (3,-2)) z := by
  have h : lane104_1091∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1091 := by simp [room96,lane104_1091];omega
  have A : 2*z.2+lane104_1091.g.p≤(k:ℤ) := by simp [lane104_1091];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_424 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (2,5)) (add45 z (3,-2)) z := by
  have h : lane104_1091∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1091 := by simp [room96,lane104_1091];omega
  have A : 2*z.2+lane104_1091.g.p≤(k:ℤ) := by simp [lane104_1091];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_425 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 11 11 27) :
    Win n k (add45 z (2,5)) (add45 z (3,-2)) z := by
  have h : lane104_1091∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1091 := by simp [room96,lane104_1091];omega
  have A : 2*z.2+lane104_1091.g.p≤(k:ℤ) := by simp [lane104_1091];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_426 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (2,5)) (add45 z (3,-2)) z := by
  have h : lane104_1091∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1091 := by simp [room96,lane104_1091];omega
  have A : 2*z.2+lane104_1091.g.p≤(k:ℤ) := by simp [lane104_1091];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_427 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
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
      have M := lipNode107_7_155 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,5)=(2,5) := by decide
      have q : add45 (1,0) (-3,-2)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_247 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,5)=(2,5) := by decide
      have q : add45 (-1,0) (-1,-2)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_204 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-2,-3)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_233 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,6)=(2,5) := by decide
      have q : add45 (0,-1) (-2,-1)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_181 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,6)=(2,5) := by decide
      have q : add45 (1,-1) (-3,-1)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_244 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,4)=(2,5) := by decide
      have q : add45 (-1,1) (-1,-3)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_428 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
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
      have M := lipNode107_7_157 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,5)=(2,5) := by decide
      have q : add45 (1,0) (-3,-2)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_248 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,5)=(2,5) := by decide
      have q : add45 (-1,0) (-1,-2)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_205 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-2,-3)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_234 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,6)=(2,5) := by decide
      have q : add45 (0,-1) (-2,-1)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_183 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,6)=(2,5) := by decide
      have q : add45 (1,-1) (-3,-1)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_245 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,4)=(2,5) := by decide
      have q : add45 (-1,1) (-1,-3)=(-2,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_429 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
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
      have M := lipNode107_7_178 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,6)=(2,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_249 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,6)=(2,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_217 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_152 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_430 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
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
      have M := lipNode107_7_179 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,6)=(2,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_250 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,6)=(2,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_218 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_153 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_431 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (2,6)) (add45 z (-1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-1,-2))
      (u:=(2,5)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,5) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_208 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_143 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,4)=(2,5) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_186 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,6)=(2,5) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_432 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (2,6)) (add45 z (-1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-1,-2))
      (u:=(2,5)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,5) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_210 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_145 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,4)=(2,5) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_187 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,6)=(2,5) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_433 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
    Win n k (add45 z (2,6)) (add45 z (3,-1)) z := by
  have h : lane104_1089∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1089 := by simp [room96,lane104_1089];omega
  have A : 2*z.2+lane104_1089.g.p≤(k:ℤ) := by simp [lane104_1089];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_434 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (2,6)) (add45 z (3,-1)) z := by
  have h : lane104_1089∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1089 := by simp [room96,lane104_1089];omega
  have A : 2*z.2+lane104_1089.g.p≤(k:ℤ) := by simp [lane104_1089];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_435 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 29) :
    Win n k (add45 z (2,6)) (add45 z (3,-1)) z := by
  have h : lane104_1089∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1089 := by simp [room96,lane104_1089];omega
  have A : 2*z.2+lane104_1089.g.p≤(k:ℤ) := by simp [lane104_1089];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_436 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
    Win n k (add45 z (2,6)) (add45 z (3,-1)) z := by
  have h : lane104_1089∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1089 := by simp [room96,lane104_1089];omega
  have A : 2*z.2+lane104_1089.g.p≤(k:ℤ) := by simp [lane104_1089];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_437 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 10 16 31) :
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
      have M := lipNode107_7_101 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_226 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_148 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_78 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_215 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_438 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 31) :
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
      have M := lipNode107_7_102 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,5)=(1,5) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_227 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,5)=(1,5) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_149 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,4)=(1,5) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_79 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,4)=(1,5) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_216 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,4)=(1,5) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_439 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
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
      have M := lipNode107_7_116 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_234 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_157 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_84 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_440 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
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
      have M := lipNode107_7_118 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_236 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_159 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_86 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_441 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 31) :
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
      have M := lipNode107_7_121 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_90 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_219 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_442 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 31) :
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
      have M := lipNode107_7_122 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_91 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_220 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_443 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 33) :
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
      have M := lipNode107_7_123 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_92 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_221 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_444 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 9 13 27) :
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
      have M := lipNode107_7_142 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,4)=(2,4) := by decide
      have q : add45 (1,0) (-2,-3)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_201 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,3)=(2,4) := by decide
      have q : add45 (0,1) (-1,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_219 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,5)=(2,4) := by decide
      have q : add45 (0,-1) (-1,-2)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_138 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,3)=(2,4) := by decide
      have q : add45 (1,1) (-2,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_445 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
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
      have M := lipNode107_7_143 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,4)=(2,4) := by decide
      have q : add45 (1,0) (-2,-3)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_202 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,3)=(2,4) := by decide
      have q : add45 (0,1) (-1,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_220 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,5)=(2,4) := by decide
      have q : add45 (0,-1) (-1,-2)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_139 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,3)=(2,4) := by decide
      have q : add45 (1,1) (-2,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_446 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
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
      have M := lipNode107_7_144 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,4)=(2,4) := by decide
      have q : add45 (1,0) (-2,-3)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_203 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,3)=(2,4) := by decide
      have q : add45 (0,1) (-1,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_221 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,5)=(2,4) := by decide
      have q : add45 (0,-1) (-1,-2)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_140 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,3)=(2,4) := by decide
      have q : add45 (1,1) (-2,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_447 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 13 10 12 27) :
    Win n k (add45 z (3,5)) (add45 z (-1,-2)) z := by
  have h : lane104_709∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_709 := by simp [room96,lane104_709];omega
  have A : 2*z.2+lane104_709.g.p≤(k:ℤ) := by simp [lane104_709];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_448 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
    Win n k (add45 z (3,6)) (add45 z (-2,-1)) z := by
  have h : lane104_687∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_687 := by simp [room96,lane104_687];omega
  have A : 2*z.2+lane104_687.g.p≤(k:ℤ) := by simp [lane104_687];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_7_449 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 29) :
    Win n k (add45 z (3,6)) (add45 z (-1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,6)) (q:=(-1,-2))
      (u:=(2,5)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,5) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_208 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_143 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,4)=(2,5) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_186 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,6)=(2,5) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_450 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 9 15 29) :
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
      have M := lipNode107_7_245 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,4)=(3,5) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_205 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,4)=(3,5) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_234 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,6)=(3,5) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_451 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 29) :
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
      have M := lipNode107_7_246 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,4)=(3,5) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_206 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,4)=(3,5) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_236 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,6)=(3,5) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_452 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-3,7)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,7)) (q:=(1,-2))
      (u:=(-2,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_265 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_288 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_314 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,7)=(-2,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_453 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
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
      have M := lipNode107_7_255 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,6)=(-2,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_308 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_268 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_295 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_454 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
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
      have M := lipNode107_7_251 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_262 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_271 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_455 {n k : ℕ} {z : P45}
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
      have M := lipNode107_7_252 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,4)=(-3,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_263 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,4)=(-3,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_273 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,6)=(-3,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_456 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-2,7)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,7)) (q:=(1,-2))
      (u:=(-2,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_264 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_287 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_313 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,7)=(-2,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_457 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-2,7)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,7)) (q:=(1,-2))
      (u:=(-2,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_265 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_288 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_314 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,7)=(-2,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_458 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (-1,5)) (add45 z (1,-4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,5)) (q:=(1,-4))
      (u:=(-2,4)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,4) (1,-4)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_282 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,4)=(-2,4) := by decide
      have q : add45 (-1,0) (2,-4)=(1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_257 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,3)=(-2,4) := by decide
      have q : add45 (0,1) (1,-5)=(1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_265 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,5)=(-2,4) := by decide
      have q : add45 (0,-1) (1,-3)=(1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_277 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,3)=(-2,4) := by decide
      have q : add45 (-1,1) (2,-5)=(1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_288 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,5)=(-2,4) := by decide
      have q : add45 (-1,-1) (2,-3)=(1,-4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_459 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (-1,5)) (add45 z (1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,5)) (q:=(1,-3))
      (u:=(-2,4)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,4) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_284 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,4)=(-2,4) := by decide
      have q : add45 (-1,0) (2,-3)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_258 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,3)=(-2,4) := by decide
      have q : add45 (0,1) (1,-4)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_267 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,5)=(-2,4) := by decide
      have q : add45 (0,-1) (1,-2)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_278 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,3)=(-2,4) := by decide
      have q : add45 (-1,1) (2,-4)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_460 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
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
      have M := lipNode107_7_272 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_356 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_291 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_333 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_461 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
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
      have M := lipNode107_7_259 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,4)=(-2,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_283 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,4)=(-2,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_297 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,6)=(-2,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_462 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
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
      have M := lipNode107_7_261 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,4)=(-2,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_285 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,4)=(-2,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_298 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,6)=(-2,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_463 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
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
      have M := lipNode107_7_350 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_266 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_326 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_464 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-1,7)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(1,-2))
      (u:=(-2,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_264 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_287 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_313 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,7)=(-2,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_465 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-1,7)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(1,-2))
      (u:=(-2,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_265 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_288 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_314 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,7)=(-2,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_466 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (-1,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(3,-2))
      (u:=(-1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_361 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_269 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_344 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_467 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 34) :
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
      have M := lipNode107_7_315 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,7)=(-2,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_253 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,6)=(-2,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_299 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,6)=(-2,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_468 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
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
      have M := lipNode107_7_316 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,7)=(-2,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_254 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,6)=(-2,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_302 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,6)=(-2,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_469 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 36) :
    Win n k (add45 z (-1,8)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,8)) (q:=(3,-1))
      (u:=(-2,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_256 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,7)=(-2,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_317 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,7)=(-2,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_274 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,6)=(-2,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_307 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,6)=(-2,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_470 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (0,5)) (add45 z (2,-4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,5)) (q:=(2,-4))
      (u:=(0,5)) (v:=(0,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,5) (0,-2)=[(1,0),(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_286 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,5)=(0,5) := by decide
      have q : add45 (1,0) (-1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_376 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,5)=(0,5) := by decide
      have q : add45 (-1,0) (1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_279 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,4)=(0,5) := by decide
      have q : add45 (1,1) (-1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_369 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,4)=(0,5) := by decide
      have q : add45 (-1,1) (1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_471 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (0,5)) (add45 z (2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,5)) (q:=(2,-3))
      (u:=(-1,4)) (v:=(2,-3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,4) (2,-3)=[(1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_260 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,4)=(-1,4) := by decide
      have q : add45 (1,0) (1,-3)=(2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_278 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,3)=(-1,4) := by decide
      have q : add45 (0,1) (2,-4)=(2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_258 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,3)=(-1,4) := by decide
      have q : add45 (1,1) (1,-4)=(2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_267 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,5)=(-1,4) := by decide
      have q : add45 (1,-1) (1,-2)=(2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_318 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,3)=(-1,4) := by decide
      have q : add45 (-1,1) (3,-4)=(2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_328 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,5)=(-1,4) := by decide
      have q : add45 (-1,-1) (3,-2)=(2,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_472 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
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
      have M := lipNode107_7_280 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,4)=(-1,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_319 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_342 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,6)=(-1,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_473 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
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
      have M := lipNode107_7_281 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,4)=(-1,5) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_320 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_343 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,6)=(-1,5) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_474 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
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
      have M := lipNode107_7_304 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_401 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_333 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_291 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_385 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_475 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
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
      have M := lipNode107_7_305 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_402 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_334 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_292 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_386 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_476 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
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
      have M := lipNode107_7_303 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_400 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_331 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_289 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_384 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_477 {n k : ℕ} {z : P45}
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
      have M := lipNode107_7_306 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_403 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_335 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_293 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_387 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_478 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (0,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(2,-1))
      (u:=(-1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_351 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_267 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_328 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_479 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (0,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,-2))
      (u:=(0,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_310 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_408 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_345 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_392 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_480 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (0,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,-2))
      (u:=(0,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_311 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_409 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_346 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_393 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_481 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (0,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(3,-2))
      (u:=(0,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_312 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_410 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_347 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_394 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_482 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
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
      have M := lipNode107_7_271 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_355 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_290 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_332 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_483 {n k : ℕ} {z : P45}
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
      have M := lipNode107_7_273 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,6)=(-1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_357 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_294 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_336 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_484 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 34) :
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
      have M := lipNode107_7_362 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_270 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_346 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_485 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (0,8)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,8)) (q:=(3,-1))
      (u:=(-1,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_275 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,7)=(-1,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_365 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_300 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,6)=(-1,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_352 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_486 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 36) :
    Win n k (add45 z (0,8)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,8)) (q:=(3,-1))
      (u:=(-1,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_276 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,7)=(-1,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_366 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_301 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,6)=(-1,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_353 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_487 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (1,6)) (add45 z (-2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(-2,-3))
      (u:=(1,6)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_341 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_321 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_422 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_488 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (1,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(1,-2))
      (u:=(1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_434 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_323 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_424 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_489 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 13 11 30) :
    Win n k (add45 z (1,6)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,6)) (q:=(1,-2))
      (u:=(1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_435 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_324 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_425 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_490 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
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
      have M := lipNode107_7_433 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_322 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_423 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_491 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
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
      have M := lipNode107_7_436 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_325 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,5)=(1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_426 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_492 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (1,7)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(-3,-2))
      (u:=(1,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_359 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,7)=(1,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_338 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_431 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_493 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (1,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(3,-2))
      (u:=(0,6)) (v:=(3,-2)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (3,-2)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_395 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (4,-2)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_363 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,7)=(0,6) := by decide
      have q : add45 (0,-1) (3,-1)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_287 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (2,-3)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_313 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,7)=(0,6) := by decide
      have q : add45 (1,-1) (2,-1)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_379 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (4,-3)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_411 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,7)=(0,6) := by decide
      have q : add45 (-1,-1) (4,-1)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_494 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (1,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(3,-2))
      (u:=(0,6)) (v:=(3,-2)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (3,-2)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_396 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (4,-2)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_364 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,7)=(0,6) := by decide
      have q : add45 (0,-1) (3,-1)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_288 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (2,-3)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_314 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,7)=(0,6) := by decide
      have q : add45 (1,-1) (2,-1)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_380 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (4,-3)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_412 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,7)=(0,6) := by decide
      have q : add45 (-1,-1) (4,-1)=(3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_495 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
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
      have M := lipNode107_7_297 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_397 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_327 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_381 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_496 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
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
      have M := lipNode107_7_298 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_398 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_329 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_382 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_497 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (1,7)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(4,-2))
      (u:=(0,6)) (v:=(4,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (4,-2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_302 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (3,-2)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_399 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (5,-2)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_330 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (4,-3)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_367 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,7)=(0,6) := by decide
      have q : add45 (0,-1) (4,-1)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_316 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,7)=(0,6) := by decide
      have q : add45 (1,-1) (3,-1)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_383 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,5)=(0,6) := by decide
      have q : add45 (-1,1) (5,-3)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_413 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,7)=(0,6) := by decide
      have q : add45 (-1,-1) (5,-1)=(4,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_498 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (1,8)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(-3,-1))
      (u:=(0,7)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_309 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_407 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_339 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_296 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,6)=(0,7) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_499 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (1,8)) (add45 z (-2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(-2,-1))
      (u:=(1,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_360 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,7)=(1,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_340 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_432 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_500 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (1,8)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(3,-1))
      (u:=(0,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_313 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_411 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_348 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_395 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_501 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 36) :
    Win n k (add45 z (1,8)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(3,-1))
      (u:=(0,7)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_314 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_412 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_349 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_396 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_502 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (1,8)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(4,-1))
      (u:=(0,7)) (v:=(4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_316 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,7)=(0,7) := by decide
      have q : add45 (1,0) (3,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_413 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (5,-1)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_354 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,6)=(0,7) := by decide
      have q : add45 (0,1) (4,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_302 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,6)=(0,7) := by decide
      have q : add45 (1,1) (3,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_399 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (5,-2)=(4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_503 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (2,6)) (add45 z (-2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-2,-3))
      (u:=(2,6)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_391 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,6)=(2,6) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_371 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_447 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,5)=(2,6) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_504 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (2,6)) (add45 z (-1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,6)) (q:=(-1,-3))
      (u:=(2,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_388 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,6)=(2,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_448 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,6)=(2,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_415 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_370 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_505 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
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
      have M := lipNode107_7_419 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_372 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_405 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,7)=(2,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_506 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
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
      have M := lipNode107_7_420 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_373 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_406 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,7)=(2,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_507 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (2,7)) (add45 z (-3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(-3,-2))
      (u:=(2,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_404 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,7)=(2,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_389 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,6)=(2,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_449 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,6)=(2,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_508 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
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
      have M := lipNode107_7_342 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_437 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_377 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_427 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_509 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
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
      have M := lipNode107_7_343 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,6)=(1,6) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_438 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,6)=(1,6) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_378 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,5)=(1,6) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_428 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,5)=(1,6) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_510 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (2,8)) (add45 z (-3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,8)) (q:=(-3,-1))
      (u:=(1,7)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_358 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,7)=(1,7) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_443 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,7)=(1,7) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_390 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,6)=(1,7) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_337 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_511 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (2,8)) (add45 z (-2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,8)) (q:=(-2,-1))
      (u:=(1,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_360 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,7)=(1,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_340 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_432 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_512 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (3,6)) (add45 z (-1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,6)) (q:=(-1,-3))
      (u:=(2,5)) (v:=(-1,-3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,5) (-1,-3)=[(1,0),(0,1),(0,-1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_375 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,5)=(2,5) := by decide
      have q : add45 (1,0) (-2,-3)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_414 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,4)=(2,5) := by decide
      have q : add45 (0,1) (-1,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_432 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,6)=(2,5) := by decide
      have q : add45 (0,-1) (-1,-2)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_368 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,4)=(2,5) := by decide
      have q : add45 (1,1) (-2,-4)=(-1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_513 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 10 14 30) :
    Win n k (add45 z (3,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,6)) (q:=(3,-2))
      (u:=(3,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_444 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,5)=(3,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_416 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,5)=(3,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_441 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,7)=(3,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_514 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 11 13 30) :
    Win n k (add45 z (3,6)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,6)) (q:=(3,-2))
      (u:=(3,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_445 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,5)=(3,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_417 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,5)=(3,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_442 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,7)=(3,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_515 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (3,7)) (add45 z (-1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,7)) (q:=(-1,-2))
      (u:=(2,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_421 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,5)=(2,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_374 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,5)=(2,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_407 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,7)=(2,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_516 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (3,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,7)) (q:=(3,-1))
      (u:=(3,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_439 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,7)=(3,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_429 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,6)=(3,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_450 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (4,6)=(3,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_517 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 32) :
    Win n k (add45 z (3,7)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,7)) (q:=(3,-1))
      (u:=(3,7)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,7) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_440 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,7)=(3,7) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_430 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,6)=(3,7) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_451 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (4,6)=(3,7) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_518 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 11 15 32) :
    Win n k (add45 z (4,7)) (add45 z (-1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,7)) (q:=(-1,-2))
      (u:=(3,6)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,6) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_446 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,5)=(3,6) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_418 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,5)=(3,6) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_443 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,7)=(3,6) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_519 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (-2,7)) (add45 z (1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,7)) (q:=(1,-3))
      (u:=(-2,7)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,7) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_453 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,6)=(-2,7) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_463 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,6)=(-2,7) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_467 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,8)=(-2,7) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_520 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (-1,7)) (add45 z (1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(1,-3))
      (u:=(-1,7)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_460 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,6)=(-1,7) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_474 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_484 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,8)=(-1,7) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_521 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (-1,7)) (add45 z (2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(2,-3))
      (u:=(-1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_482 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_454 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_476 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_522 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,8)) (add45 z (2,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,8)) (q:=(2,7))
      (u:=(-1,8)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,8) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_485 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,8)=(-1,8) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_456 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,7)=(-1,8) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_479 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,7)=(-1,8) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_523 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 37) :
    Win n k (add45 z (-1,9)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,9)) (q:=(2,-1))
      (u:=(-2,8)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,8) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_469 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,8)=(-2,8) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_452 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,7)=(-2,8) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_466 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,7)=(-2,8) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_524 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (0,7)) (add45 z (1,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(1,-3))
      (u:=(-1,6)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_475 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (2,-3)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_458 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (1,-4)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_465 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,7)=(-1,6) := by decide
      have q : add45 (0,-1) (1,-2)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_470 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (2,-4)=(1,-3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_525 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (0,7)) (add45 z (1,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(1,-2))
      (u:=(-1,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_459 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,5)=(-1,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_471 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_478 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,7)=(-1,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_526 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (0,7)) (add45 z (2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,7)) (q:=(2,-3))
      (u:=(0,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_495 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_461 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,6)=(0,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_490 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_527 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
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
      have M := lipNode107_7_483 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,7)=(-1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_455 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,6)=(-1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_477 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,6)=(-1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_528 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,8)) (add45 z (2,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,8)) (q:=(2,7))
      (u:=(0,8)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,8) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_500 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,8)=(0,8) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_464 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,7)=(0,8) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_493 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,7)=(0,8) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_529 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,8)) (add45 z (3,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,8)) (q:=(3,7))
      (u:=(0,8)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,8) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_468 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,8)=(0,8) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_502 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,8)=(0,8) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_481 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,7)=(0,8) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_497 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,7)=(0,8) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_530 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 37) :
    Win n k (add45 z (0,9)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,9)) (q:=(2,-1))
      (u:=(-1,8)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,8) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_486 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,8)=(-1,8) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_457 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,7)=(-1,8) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_480 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,7)=(-1,8) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_531 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (1,7)) (add45 z (2,-3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(2,-3))
      (u:=(1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_508 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,7)=(1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_472 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_505 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_532 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (1,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,7)) (q:=(3,-2))
      (u:=(1,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_509 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,7)=(1,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_473 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,6)=(1,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_506 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,6)=(1,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_533 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
    Win n k (add45 z (1,8)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(2,-1))
      (u:=(0,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_496 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,7)=(0,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_462 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,6)=(0,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_491 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,6)=(0,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_534 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 37) :
    Win n k (add45 z (1,9)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,9)) (q:=(2,-1))
      (u:=(0,8)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,8) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_501 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,8)=(0,8) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_465 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,7)=(0,8) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_494 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,7)=(0,8) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_535 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (2,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(3,-2))
      (u:=(2,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_516 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,7)=(2,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_488 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,6)=(2,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_513 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,6)=(2,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_536 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (2,7)) (add45 z (3,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(3,-2))
      (u:=(2,7)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,7) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_517 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,7)=(2,7) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_489 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,6)=(2,7) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_514 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,6)=(2,7) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_537 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (2,7)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,7)) (q:=(4,-2))
      (u:=(2,7)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,7) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_504 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,6)=(2,7) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_487 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,6)=(2,7) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_499 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,8)=(2,7) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_538 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (2,8)) (add45 z (3,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,8)) (q:=(3,-1))
      (u:=(2,8)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,8) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_498 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,8)=(2,8) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_492 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,7)=(2,8) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_515 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,7)=(2,8) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_539 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (2,8)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,8)) (q:=(4,-1))
      (u:=(2,8)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,8) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_498 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,8)=(2,8) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_492 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,7)=(2,8) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_515 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,7)=(2,8) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_540 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (3,7)) (add45 z (4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,7)) (q:=(4,-2))
      (u:=(3,7)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,7) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_512 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,6)=(3,7) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_503 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,6)=(3,7) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_511 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,8)=(3,7) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_541 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (3,8)) (add45 z (4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,8)) (q:=(4,-1))
      (u:=(3,8)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,8) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_510 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,8)=(3,8) := by decide
      have q : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_507 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,7)=(3,8) := by decide
      have q : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_518 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (4,7)=(3,8) := by decide
      have q : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_542 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,8)) (add45 z (1,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,8)) (q:=(1,7))
      (u:=(-2,8)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,8) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_519 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,7)=(-2,8) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_521 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,7)=(-2,8) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_523 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,9)=(-2,8) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_543 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,8)) (add45 z (1,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,8)) (q:=(1,7))
      (u:=(-1,8)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,8) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_520 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,7)=(-1,8) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_526 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,7)=(-1,8) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_530 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,9)=(-1,8) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_544 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,8)) (add45 z (1,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,8)) (q:=(1,7))
      (u:=(0,8)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,8) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_524 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,7)=(0,8) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_531 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,7)=(0,8) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_534 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,9)=(0,8) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_545 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,8)) (add45 z (2,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(2,7))
      (u:=(1,8)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,8) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_538 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,8)=(1,8) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_525 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,7)=(1,8) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_535 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,7)=(1,8) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_546 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,8)) (add45 z (3,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,8)) (q:=(3,7))
      (u:=(1,8)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,8) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_527 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,8)=(1,8) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_539 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,8)=(1,8) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_532 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,7)=(1,8) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_537 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,7)=(1,8) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_7_547 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,8)) (add45 z (3,7)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,8)) (q:=(3,7))
      (u:=(2,8)) (v:=(3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,8) (3,-1)=[(1,0),(-1,0),(0,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_533 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,8)=(2,8) := by decide
      have q : add45 (1,0) (2,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_541 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,8)=(2,8) := by decide
      have q : add45 (-1,0) (4,-1)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_536 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,7)=(2,8) := by decide
      have q : add45 (0,1) (3,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_7_540 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,7)=(2,8) := by decide
      have q : add45 (-1,1) (4,-2)=(3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem lipHub107_7_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,8)) (add45 z (1,7)) z :=
  lipNode107_7_542 fit

#print axioms lipHub107_7_1_1
theorem lipHub107_7_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,8)) (add45 z (1,7)) z :=
  lipNode107_7_543 fit

#print axioms lipHub107_7_2_1
theorem lipHub107_7_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,8)) (add45 z (2,7)) z :=
  lipNode107_7_522 fit

#print axioms lipHub107_7_2_2
theorem lipHub107_7_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,8)) (add45 z (1,7)) z :=
  lipNode107_7_544 fit

#print axioms lipHub107_7_3_1
theorem lipHub107_7_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,8)) (add45 z (2,7)) z :=
  lipNode107_7_528 fit

#print axioms lipHub107_7_3_2
theorem lipHub107_7_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,8)) (add45 z (3,7)) z :=
  lipNode107_7_529 fit

#print axioms lipHub107_7_3_3
theorem lipHub107_7_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,8)) (add45 z (2,7)) z :=
  lipNode107_7_545 fit

#print axioms lipHub107_7_4_2
theorem lipHub107_7_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,8)) (add45 z (3,7)) z :=
  lipNode107_7_546 fit

#print axioms lipHub107_7_4_3
theorem lipHub107_7_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,8)) (add45 z (3,7)) z :=
  lipNode107_7_547 fit

#print axioms lipHub107_7_5_3
end OMA.S_oeis_a225551.SolUpper107
