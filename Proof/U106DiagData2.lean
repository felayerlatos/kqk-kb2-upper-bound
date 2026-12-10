import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_DiagData2_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 16 20) :
    Win n k (add45 z (-3,1)) (add45 z (2,1)) z := by
  have h : lane104_828∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_828 := by simp [room96,lane104_828];omega
  have A : 2*z.2+lane104_828.g.p≤(k:ℤ) := by simp [lane104_828];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 18 24) :
    Win n k (add45 z (-3,3)) (add45 z (-4,1)) z := by
  have h : lane104_158∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_158 := by simp [room96,lane104_158];omega
  have A : 2*z.2+lane104_158.g.p≤(k:ℤ) := by simp [lane104_158];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 7 19 26) :
    Win n k (add45 z (-3,4)) (add45 z (-4,2)) z := by
  have h : lane104_100∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_100 := by simp [room96,lane104_100];omega
  have A : 2*z.2+lane104_100.g.p≤(k:ℤ) := by simp [lane104_100];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 18 22) :
    Win n k (add45 z (-2,2)) (add45 z (3,2)) z := by
  have h : lane104_252∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_252 := by simp [room96,lane104_252];omega
  have A : 2*z.2+lane104_252.g.p≤(k:ℤ) := by simp [lane104_252];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 19 24) :
    Win n k (add45 z (-2,3)) (add45 z (-3,1)) z := by
  have h : lane96_380∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_380 := by simp [room96,lane96_380];omega
  have A : 2*z.2+lane96_380.g.p≤(k:ℤ) := by simp [lane96_380];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 6 20 26) :
    Win n k (add45 z (-2,4)) (add45 z (-3,2)) z := by
  have h : lane96_154∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_154 := by simp [room96,lane96_154];omega
  have A : 2*z.2+lane96_154.g.p≤(k:ℤ) := by simp [lane96_154];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 17 20) :
    Win n k (add45 z (-1,2)) (add45 z (-4,-2)) z := by
  have h : lane104_580∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_580 := by simp [room96,lane104_580];omega
  have A : 2*z.2+lane104_580.g.p≤(k:ℤ) := by simp [lane104_580];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 22) :
    Win n k (add45 z (-1,2)) (add45 z (-4,-2)) z := by
  have h : lane104_580∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_580 := by simp [room96,lane104_580];omega
  have A : 2*z.2+lane104_580.g.p≤(k:ℤ) := by simp [lane104_580];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 22) :
    Win n k (add45 z (-1,2)) (add45 z (4,2)) z := by
  have h : lane104_242∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_242 := by simp [room96,lane104_242];omega
  have A : 2*z.2+lane104_242.g.p≤(k:ℤ) := by simp [lane104_242];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 18 22) :
    Win n k (add45 z (-1,3)) (add45 z (-4,-1)) z := by
  have h : lane104_578∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_578 := by simp [room96,lane104_578];omega
  have A : 2*z.2+lane104_578.g.p≤(k:ℤ) := by simp [lane104_578];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 20 24) :
    Win n k (add45 z (-1,3)) (add45 z (-4,-1)) z := by
  have h : lane104_578∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_578 := by simp [room96,lane104_578];omega
  have A : 2*z.2+lane104_578.g.p≤(k:ℤ) := by simp [lane104_578];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 20 24) :
    Win n k (add45 z (-1,3)) (add45 z (-2,1)) z := by
  have h : lane104_50∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_50 := by simp [room96,lane104_50];omega
  have A : 2*z.2+lane104_50.g.p≤(k:ℤ) := by simp [lane104_50];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 18 22) :
    Win n k (add45 z (-1,3)) (add45 z (1,3)) z := by
  have h : lane104_598∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_598 := by simp [room96,lane104_598];omega
  have A : 2*z.2+lane104_598.g.p≤(k:ℤ) := by simp [lane104_598];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 19 24) :
    Win n k (add45 z (-1,3)) (add45 z (1,5)) z := by
  have h : lane104_836∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_836 := by simp [room96,lane104_836];omega
  have A : 2*z.2+lane104_836.g.p≤(k:ℤ) := by simp [lane104_836];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 20 24) :
    Win n k (add45 z (-1,3)) (add45 z (2,1)) z := by
  have h : lane104_238∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_238 := by simp [room96,lane104_238];omega
  have A : 2*z.2+lane104_238.g.p≤(k:ℤ) := by simp [lane104_238];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 18 20) :
    Win n k (add45 z (0,2)) (add45 z (-4,-3)) z := by
  have h : lane104_685∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_685 := by simp [room96,lane104_685];omega
  have A : 2*z.2+lane104_685.g.p≤(k:ℤ) := by simp [lane104_685];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 20 22) :
    Win n k (add45 z (0,2)) (add45 z (-4,-3)) z := by
  have h : lane104_685∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_685 := by simp [room96,lane104_685];omega
  have A : 2*z.2+lane104_685.g.p≤(k:ℤ) := by simp [lane104_685];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 18 20) :
    Win n k (add45 z (0,2)) (add45 z (-3,-2)) z := by
  have h : lane96_337∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_337 := by simp [room96,lane96_337];omega
  have A : 2*z.2+lane96_337.g.p≤(k:ℤ) := by simp [lane96_337];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 20 22) :
    Win n k (add45 z (0,2)) (add45 z (-3,-2)) z := by
  have h : lane96_337∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_337 := by simp [room96,lane96_337];omega
  have A : 2*z.2+lane96_337.g.p≤(k:ℤ) := by simp [lane96_337];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 22) :
    Win n k (add45 z (0,2)) (add45 z (2,4)) z := by
  have h : lane104_834∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_834 := by simp [room96,lane104_834];omega
  have A : 2*z.2+lane104_834.g.p≤(k:ℤ) := by simp [lane104_834];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 22) :
    Win n k (add45 z (0,3)) (add45 z (-4,-2)) z := by
  have h : lane104_547∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_547 := by simp [room96,lane104_547];omega
  have A : 2*z.2+lane104_547.g.p≤(k:ℤ) := by simp [lane104_547];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 21 24) :
    Win n k (add45 z (0,3)) (add45 z (-4,-2)) z := by
  have h : lane104_547∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_547 := by simp [room96,lane104_547];omega
  have A : 2*z.2+lane104_547.g.p≤(k:ℤ) := by simp [lane104_547];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 22) :
    Win n k (add45 z (0,3)) (add45 z (-3,-1)) z := by
  have h : lane104_585∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_585 := by simp [room96,lane104_585];omega
  have A : 2*z.2+lane104_585.g.p≤(k:ℤ) := by simp [lane104_585];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 21 24) :
    Win n k (add45 z (0,3)) (add45 z (-3,-1)) z := by
  have h : lane104_585∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_585 := by simp [room96,lane104_585];omega
  have A : 2*z.2+lane104_585.g.p≤(k:ℤ) := by simp [lane104_585];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 22) :
    Win n k (add45 z (0,3)) (add45 z (2,3)) z := by
  have h : lane104_594∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_594 := by simp [room96,lane104_594];omega
  have A : 2*z.2+lane104_594.g.p≤(k:ℤ) := by simp [lane104_594];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 20 24) :
    Win n k (add45 z (0,3)) (add45 z (2,5)) z := by
  have h : lane104_234∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_234 := by simp [room96,lane104_234];omega
  have A : 2*z.2+lane104_234.g.p≤(k:ℤ) := by simp [lane104_234];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 21 24) :
    Win n k (add45 z (0,3)) (add45 z (3,1)) z := by
  have h : lane104_244∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_244 := by simp [room96,lane104_244];omega
  have A : 2*z.2+lane104_244.g.p≤(k:ℤ) := by simp [lane104_244];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 20 24) :
    Win n k (add45 z (0,4)) (add45 z (-4,-1)) z := by
  have h : lane104_673∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_673 := by simp [room96,lane104_673];omega
  have A : 2*z.2+lane104_673.g.p≤(k:ℤ) := by simp [lane104_673];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 22 26) :
    Win n k (add45 z (0,4)) (add45 z (-4,-1)) z := by
  have h : lane104_673∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_673 := by simp [room96,lane104_673];omega
  have A : 2*z.2+lane104_673.g.p≤(k:ℤ) := by simp [lane104_673];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 22 26) :
    Win n k (add45 z (0,4)) (add45 z (-1,2)) z := by
  have h : lane96_91∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_91 := by simp [room96,lane96_91];omega
  have A : 2*z.2+lane96_91.g.p≤(k:ℤ) := by simp [lane96_91];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 20 22) :
    Win n k (add45 z (1,3)) (add45 z (-2,-1)) z := by
  have h : lane104_513∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_513 := by simp [room96,lane104_513];omega
  have A : 2*z.2+lane104_513.g.p≤(k:ℤ) := by simp [lane104_513];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 22 24) :
    Win n k (add45 z (1,3)) (add45 z (-2,-1)) z := by
  have h : lane104_513∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_513 := by simp [room96,lane104_513];omega
  have A : 2*z.2+lane104_513.g.p≤(k:ℤ) := by simp [lane104_513];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 21 24) :
    Win n k (add45 z (1,4)) (add45 z (-3,-1)) z := by
  have h : lane96_165∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_165 := by simp [room96,lane96_165];omega
  have A : 2*z.2+lane96_165.g.p≤(k:ℤ) := by simp [lane96_165];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 3 23 26) :
    Win n k (add45 z (1,4)) (add45 z (-3,-1)) z := by
  have h : lane96_165∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_165 := by simp [room96,lane96_165];omega
  have A : 2*z.2+lane96_165.g.p≤(k:ℤ) := by simp [lane96_165];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData2_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 20 20) :
    Win n k (add45 z (2,2)) (add45 z (-2,-3)) z := by
  have h : lane104_701∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_701 := by simp [room96,lane104_701];omega
  have A : 2*z.2+lane104_701.g.p≤(k:ℤ) := by simp [lane104_701];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 0 22 22) :
    Win n k (add45 z (2,2)) (add45 z (-2,-3)) z := by
  have h : lane104_701∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_701 := by simp [room96,lane104_701];omega
  have A : 2*z.2+lane104_701.g.p≤(k:ℤ) := by simp [lane104_701];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 22 24) :
    Win n k (add45 z (2,4)) (add45 z (-2,-1)) z := by
  have h : lane104_691∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_691 := by simp [room96,lane104_691];omega
  have A : 2*z.2+lane104_691.g.p≤(k:ℤ) := by simp [lane104_691];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 2 24 26) :
    Win n k (add45 z (2,4)) (add45 z (-2,-1)) z := by
  have h : lane104_691∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_691 := by simp [room96,lane104_691];omega
  have A : 2*z.2+lane104_691.g.p≤(k:ℤ) := by simp [lane104_691];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData2_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 17 21) :
    Win n k (add45 z (-2,1)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,1)) (q:=(1,3))
      (u:=(-2,1)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,1) (3,1)=[(1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,1)=(-2,1) := by decide
      have q : add45 (1,0) (2,1)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,2)=(-2,1) := by decide
      have q : add45 (0,-1) (3,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_8 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      have q : add45 (-1,-1) (4,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 18 23) :
    Win n k (add45 z (-2,2)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,2)) (q:=(1,4))
      (u:=(-1,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (1,4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_19 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,2)=(-1,2) := by decide
      have q : add45 (-1,0) (2,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_13 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (1,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_25 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (2,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 19 25) :
    Win n k (add45 z (-2,3)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,3)) (q:=(1,5))
      (u:=(-2,3)) (v:=(-3,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,3) (-3,1)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_1 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,3)=(-2,3) := by decide
      have q : add45 (1,0) (-4,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_11 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,3)=(-2,3) := by decide
      have q : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_5 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,4)=(-2,3) := by decide
      have q : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_2 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-3,4)=(-2,3) := by decide
      have q : add45 (1,-1) (-4,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 17 21) :
    Win n k (add45 z (-1,2)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_12 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_24 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (2,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 23) :
    Win n k (add45 z (-1,2)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(2,4))
      (u:=(-1,2)) (v:=(2,0)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (2,0)=[(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_14 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (2,1)=(2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_26 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (3,1)=(2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 18 23) :
    Win n k (add45 z (-1,3)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(1,4))
      (u:=(-1,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (1,4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_19 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,2)=(-1,2) := by decide
      have q : add45 (-1,0) (2,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_13 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (1,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_25 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (2,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 20 25) :
    Win n k (add45 z (-1,3)) (add45 z (2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(2,5))
      (u:=(-1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_4 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,3)=(-1,3) := by decide
      have q : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_5 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,4)=(-1,3) := by decide
      have q : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_29 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,4)=(-1,3) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 18 21) :
    Win n k (add45 z (0,2)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(2,3))
      (u:=(0,2)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (-3,-2)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_6 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,2)=(0,2) := by decide
      have q : add45 (1,0) (-4,-2)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_22 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (-3,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_9 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (-4,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_30 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (-2,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 20 23) :
    Win n k (add45 z (0,2)) (add45 z (3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(3,4))
      (u:=(0,2)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (-3,-2)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_7 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,2)=(0,2) := by decide
      have q : add45 (1,0) (-4,-2)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_23 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (-3,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_10 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (-4,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_31 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (-2,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 23) :
    Win n k (add45 z (0,3)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(2,4))
      (u:=(0,3)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_9 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_30 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,3)=(0,3) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_17 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,2)=(0,3) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_6 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,2)=(0,3) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 21 25) :
    Win n k (add45 z (0,3)) (add45 z (3,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(3,5))
      (u:=(0,3)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_10 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_31 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,3)=(0,3) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_18 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,2)=(0,3) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_7 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,2)=(0,3) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 20 23) :
    Win n k (add45 z (1,3)) (add45 z (3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(3,4))
      (u:=(1,3)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (-3,-2)=[(1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_20 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,3)=(1,3) := by decide
      have q : add45 (1,0) (-4,-2)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_32 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (-3,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_15 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,2)=(1,3) := by decide
      have q : add45 (1,1) (-4,-3)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_27 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,4)=(1,3) := by decide
      have q : add45 (1,-1) (-4,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_34 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,2)=(1,3) := by decide
      have q : add45 (-1,1) (-2,-3)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_36 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,4)=(1,3) := by decide
      have q : add45 (-1,-1) (-2,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 22 25) :
    Win n k (add45 z (1,3)) (add45 z (4,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(4,5))
      (u:=(1,3)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (-3,-2)=[(1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_21 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,3)=(1,3) := by decide
      have q : add45 (1,0) (-4,-2)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_33 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (-3,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_16 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,2)=(1,3) := by decide
      have q : add45 (1,1) (-4,-3)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_28 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,4)=(1,3) := by decide
      have q : add45 (1,-1) (-4,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_35 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,2)=(1,3) := by decide
      have q : add45 (-1,1) (-2,-3)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_37 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,4)=(1,3) := by decide
      have q : add45 (-1,-1) (-2,-1)=(-3,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 16 20) :
    Win n k (add45 z (-3,1)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,1)) (q:=(1,2))
      (u:=(-2,0)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,0) (1,2)=[(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_38 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,1)=(-2,0) := by decide
      have q : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 16 20) :
    Win n k (add45 z (-2,1)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,1)) (q:=(1,2))
      (u:=(-2,0)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,0) (1,2)=[(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_38 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,1)=(-2,0) := by decide
      have q : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 17 22) :
    Win n k (add45 z (-2,2)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,2)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_45 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,2)=(-1,2) := by decide
      have q : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_43 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_47 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 18 24) :
    Win n k (add45 z (-2,3)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,3)) (q:=(1,4))
      (u:=(-2,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,2) (1,4)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_42 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,2)=(-2,2) := by decide
      have q : add45 (-1,0) (2,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_38 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,1)=(-2,2) := by decide
      have q : add45 (0,1) (1,3)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_40 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,3)=(-2,2) := by decide
      have q : add45 (0,-1) (1,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_44 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,3)=(-2,2) := by decide
      have q : add45 (-1,-1) (2,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 18 22) :
    Win n k (add45 z (-1,2)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_41 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,2)=(0,2) := by decide
      have q : add45 (1,0) (1,3)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_47 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (2,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_43 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (1,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_49 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (3,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 19 24) :
    Win n k (add45 z (-1,3)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(2,4))
      (u:=(-1,2)) (v:=(2,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (2,4)=[(1,0),(-1,0),(0,-1),(1,1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_39 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,2)=(-1,2) := by decide
      have q : add45 (1,0) (1,4)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_46 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,2)=(-1,2) := by decide
      have q : add45 (-1,0) (3,4)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_44 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (2,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_38 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,1)=(-1,2) := by decide
      have q : add45 (1,1) (1,3)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_40 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,3)=(-1,2) := by decide
      have q : add45 (1,-1) (1,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_48 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (3,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 20 24) :
    Win n k (add45 z (0,3)) (add45 z (3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(3,4))
      (u:=(0,2)) (v:=(3,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (3,4)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_42 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,2)=(0,2) := by decide
      have q : add45 (1,0) (2,4)=(3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_48 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (3,5)=(3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_44 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (2,5)=(3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_50 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (4,5)=(3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 17 23) :
    Win n k (add45 z (-3,3)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,3)) (q:=(1,3))
      (u:=(-2,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,2) (1,3)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_55 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,2)=(-2,2) := by decide
      have q : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_52 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,1)=(-2,2) := by decide
      have q : add45 (0,1) (1,2)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_54 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,3)=(-2,2) := by decide
      have q : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_56 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,3)=(-2,2) := by decide
      have q : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 16 19) :
    Win n k (add45 z (-2,1)) (add45 z (2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,1)) (q:=(2,1))
      (u:=(-2,0)) (v:=(2,1)) (f₀:=(1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,0) (2,1)=[(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_51 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-3,1)=(-2,0) := by decide
      have q : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 18 23) :
    Win n k (add45 z (-2,3)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,3)) (q:=(2,3))
      (u:=(-1,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (2,3)=[(1,0),(0,-1),(1,1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_53 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,2)=(-1,2) := by decide
      have q : add45 (1,0) (1,3)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_56 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (2,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_52 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,1)=(-1,2) := by decide
      have q : add45 (1,1) (1,2)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_54 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,3)=(-1,2) := by decide
      have q : add45 (1,-1) (1,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_57 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (3,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData2_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 16 22) :
    Win n k (add45 z (-2,3)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,3)) (q:=(1,2))
      (u:=(-3,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,2) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_58 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-3,3)=(-3,2) := by decide
      have q : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_59 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,1)=(-3,2) := by decide
      have q : add45 (-1,1) (2,1)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData2_60 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,3)=(-3,2) := by decide
      have q : add45 (-1,-1) (2,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem diagHub106_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 16 22) :
    Win n k (add45 z (-2,3)) (add45 z (1,2)) z :=
  flankNode106_DiagData2_61 fit

#print axioms diagHub106_2
end OMA.S_oeis_a225551.SolUpper106
