import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_DiagData0_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 6 15 22) :
    Win n k (add45 z (-2,2)) (add45 z (-6,1)) z := by
  have h : lane104_496∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_496 := by simp [room96,lane104_496];omega
  have A : 2*z.2+lane104_496.g.p≤(k:ℤ) := by simp [lane104_496];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 7 16 24) :
    Win n k (add45 z (-2,3)) (add45 z (-6,2)) z := by
  have h : lane104_494∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_494 := by simp [room96,lane104_494];omega
  have A : 2*z.2+lane104_494.g.p≤(k:ℤ) := by simp [lane104_494];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 8 17 26) :
    Win n k (add45 z (-2,4)) (add45 z (-6,3)) z := by
  have h : lane104_556∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_556 := by simp [room96,lane104_556];omega
  have A : 2*z.2+lane104_556.g.p≤(k:ℤ) := by simp [lane104_556];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 16 22) :
    Win n k (add45 z (-1,2)) (add45 z (-5,1)) z := by
  have h : lane96_342∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_342 := by simp [room96,lane96_342];omega
  have A : 2*z.2+lane96_342.g.p≤(k:ℤ) := by simp [lane96_342];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 24) :
    Win n k (add45 z (-1,3)) (add45 z (-5,1)) z := by
  have h : lane104_470∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_470 := by simp [room96,lane104_470];omega
  have A : 2*z.2+lane104_470.g.p≤(k:ℤ) := by simp [lane104_470];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 17 24) :
    Win n k (add45 z (-1,3)) (add45 z (-5,2)) z := by
  have h : lane96_340∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_340 := by simp [room96,lane96_340];omega
  have A : 2*z.2+lane96_340.g.p≤(k:ℤ) := by simp [lane96_340];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 6 15 22) :
    Win n k (add45 z (-1,3)) (add45 z (-3,4)) z := by
  have h : lane96_60∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_60 := by simp [room96,lane96_60];omega
  have A : 2*z.2+lane96_60.g.p≤(k:ℤ) := by simp [lane96_60];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 17 24) :
    Win n k (add45 z (-1,3)) (add45 z (-3,4)) z := by
  have h : lane96_60∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_60 := by simp [room96,lane96_60];omega
  have A : 2*z.2+lane96_60.g.p≤(k:ℤ) := by simp [lane96_60];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 6 19 26) :
    Win n k (add45 z (-1,4)) (add45 z (-5,2)) z := by
  have h : lane104_434∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_434 := by simp [room96,lane104_434];omega
  have A : 2*z.2+lane104_434.g.p≤(k:ℤ) := by simp [lane104_434];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 7 18 26) :
    Win n k (add45 z (-1,4)) (add45 z (-5,3)) z := by
  have h : lane96_460∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_460 := by simp [room96,lane96_460];omega
  have A : 2*z.2+lane96_460.g.p≤(k:ℤ) := by simp [lane96_460];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 7 16 24) :
    Win n k (add45 z (-1,4)) (add45 z (-3,5)) z := by
  have h : lane96_306∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_306 := by simp [room96,lane96_306];omega
  have A : 2*z.2+lane96_306.g.p≤(k:ℤ) := by simp [lane96_306];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 7 18 26) :
    Win n k (add45 z (-1,4)) (add45 z (-3,5)) z := by
  have h : lane96_306∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_306 := by simp [room96,lane96_306];omega
  have A : 2*z.2+lane96_306.g.p≤(k:ℤ) := by simp [lane96_306];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 17 22) :
    Win n k (add45 z (0,2)) (add45 z (-4,1)) z := by
  have h : lane96_83∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_83 := by simp [room96,lane96_83];omega
  have A : 2*z.2+lane96_83.g.p≤(k:ℤ) := by simp [lane96_83];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 22) :
    Win n k (add45 z (0,2)) (add45 z (-3,1)) z := by
  have h : lane104_335∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_335 := by simp [room96,lane104_335];omega
  have A : 2*z.2+lane104_335.g.p≤(k:ℤ) := by simp [lane104_335];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 15 20) :
    Win n k (add45 z (0,2)) (add45 z (-2,3)) z := by
  have h : lane96_37∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_37 := by simp [room96,lane96_37];omega
  have A : 2*z.2+lane96_37.g.p≤(k:ℤ) := by simp [lane96_37];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 17 22) :
    Win n k (add45 z (0,2)) (add45 z (-2,3)) z := by
  have h : lane96_37∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_37 := by simp [room96,lane96_37];omega
  have A : 2*z.2+lane96_37.g.p≤(k:ℤ) := by simp [lane96_37];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 5 14 20) :
    Win n k (add45 z (0,2)) (add45 z (-2,4)) z := by
  have h : lane96_763∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_763 := by simp [room96,lane96_763];omega
  have A : 2*z.2+lane96_763.g.p≤(k:ℤ) := by simp [lane96_763];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 24) :
    Win n k (add45 z (0,3)) (add45 z (-4,2)) z := by
  have h : lane96_81∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_81 := by simp [room96,lane96_81];omega
  have A : 2*z.2+lane96_81.g.p≤(k:ℤ) := by simp [lane96_81];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 24) :
    Win n k (add45 z (0,3)) (add45 z (-4,5)) z := by
  have h : lane96_579∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_579 := by simp [room96,lane96_579];omega
  have A : 2*z.2+lane96_579.g.p≤(k:ℤ) := by simp [lane96_579];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 24) :
    Win n k (add45 z (0,3)) (add45 z (-3,2)) z := by
  have h : lane104_227∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_227 := by simp [room96,lane104_227];omega
  have A : 2*z.2+lane104_227.g.p≤(k:ℤ) := by simp [lane104_227];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 24) :
    Win n k (add45 z (0,3)) (add45 z (-2,3)) z := by
  have h : lane96_127∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_127 := by simp [room96,lane96_127];omega
  have A : 2*z.2+lane96_127.g.p≤(k:ℤ) := by simp [lane96_127];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 24) :
    Win n k (add45 z (0,3)) (add45 z (-2,4)) z := by
  have h : lane96_31∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_31 := by simp [room96,lane96_31];omega
  have A : 2*z.2+lane96_31.g.p≤(k:ℤ) := by simp [lane96_31];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 6 15 22) :
    Win n k (add45 z (0,3)) (add45 z (-2,5)) z := by
  have h : lane96_41∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_41 := by simp [room96,lane96_41];omega
  have A : 2*z.2+lane96_41.g.p≤(k:ℤ) := by simp [lane96_41];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 5 20 26) :
    Win n k (add45 z (0,4)) (add45 z (-4,2)) z := by
  have h : lane104_431∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_431 := by simp [room96,lane104_431];omega
  have A : 2*z.2+lane104_431.g.p≤(k:ℤ) := by simp [lane104_431];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 6 19 26) :
    Win n k (add45 z (0,4)) (add45 z (-4,3)) z := by
  have h : lane96_137∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_137 := by simp [room96,lane96_137];omega
  have A : 2*z.2+lane96_137.g.p≤(k:ℤ) := by simp [lane96_137];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 17 24) :
    Win n k (add45 z (0,4)) (add45 z (-2,5)) z := by
  have h : lane96_23∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_23 := by simp [room96,lane96_23];omega
  have A : 2*z.2+lane96_23.g.p≤(k:ℤ) := by simp [lane96_23];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 6 19 26) :
    Win n k (add45 z (0,4)) (add45 z (-2,5)) z := by
  have h : lane96_23∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_23 := by simp [room96,lane96_23];omega
  have A : 2*z.2+lane96_23.g.p≤(k:ℤ) := by simp [lane96_23];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 22) :
    Win n k (add45 z (1,2)) (add45 z (-4,3)) z := by
  have h : lane96_551∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_551 := by simp [room96,lane96_551];omega
  have A : 2*z.2+lane96_551.g.p≤(k:ℤ) := by simp [lane96_551];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 20) :
    Win n k (add45 z (1,2)) (add45 z (-3,2)) z := by
  have h : lane96_125∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_125 := by simp [room96,lane96_125];omega
  have A : 2*z.2+lane96_125.g.p≤(k:ℤ) := by simp [lane96_125];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (1,2)) (add45 z (-2,1)) z := by
  have h : lane104_251∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_251 := by simp [room96,lane104_251];omega
  have A : 2*z.2+lane104_251.g.p≤(k:ℤ) := by simp [lane104_251];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 18) :
    Win n k (add45 z (1,2)) (add45 z (-2,3)) z := by
  have h : lane104_517∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_517 := by simp [room96,lane104_517];omega
  have A : 2*z.2+lane104_517.g.p≤(k:ℤ) := by simp [lane104_517];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 16 20) :
    Win n k (add45 z (1,2)) (add45 z (-1,3)) z := by
  have h : lane96_57∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_57 := by simp [room96,lane96_57];omega
  have A : 2*z.2+lane96_57.g.p≤(k:ℤ) := by simp [lane96_57];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 22) :
    Win n k (add45 z (1,2)) (add45 z (-1,3)) z := by
  have h : lane96_57∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_57 := by simp [room96,lane96_57];omega
  have A : 2*z.2+lane96_57.g.p≤(k:ℤ) := by simp [lane96_57];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 24) :
    Win n k (add45 z (1,3)) (add45 z (-3,1)) z := by
  have h : lane96_427∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_427 := by simp [room96,lane96_427];omega
  have A : 2*z.2+lane96_427.g.p≤(k:ℤ) := by simp [lane96_427];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 24) :
    Win n k (add45 z (1,3)) (add45 z (-3,5)) z := by
  have h : lane96_581∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_581 := by simp [room96,lane96_581];omega
  have A : 2*z.2+lane96_581.g.p≤(k:ℤ) := by simp [lane96_581];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 17 22) :
    Win n k (add45 z (1,3)) (add45 z (-2,3)) z := by
  have h : lane96_115∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_115 := by simp [room96,lane96_115];omega
  have A : 2*z.2+lane96_115.g.p≤(k:ℤ) := by simp [lane96_115];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 24) :
    Win n k (add45 z (1,3)) (add45 z (-2,3)) z := by
  have h : lane96_115∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_115 := by simp [room96,lane96_115];omega
  have A : 2*z.2+lane96_115.g.p≤(k:ℤ) := by simp [lane96_115];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 24) :
    Win n k (add45 z (1,3)) (add45 z (-1,3)) z := by
  have h : lane96_129∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_129 := by simp [room96,lane96_129];omega
  have A : 2*z.2+lane96_129.g.p≤(k:ℤ) := by simp [lane96_129];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 17 22) :
    Win n k (add45 z (1,3)) (add45 z (-1,4)) z := by
  have h : lane96_39∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_39 := by simp [room96,lane96_39];omega
  have A : 2*z.2+lane96_39.g.p≤(k:ℤ) := by simp [lane96_39];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 24) :
    Win n k (add45 z (1,3)) (add45 z (-1,4)) z := by
  have h : lane96_39∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_39 := by simp [room96,lane96_39];omega
  have A : 2*z.2+lane96_39.g.p≤(k:ℤ) := by simp [lane96_39];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 16 22) :
    Win n k (add45 z (1,3)) (add45 z (-1,5)) z := by
  have h : lane96_221∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_221 := by simp [room96,lane96_221];omega
  have A : 2*z.2+lane96_221.g.p≤(k:ℤ) := by simp [lane96_221];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 21 26) :
    Win n k (add45 z (1,4)) (add45 z (-3,2)) z := by
  have h : lane96_135∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_135 := by simp [room96,lane96_135];omega
  have A : 2*z.2+lane96_135.g.p≤(k:ℤ) := by simp [lane96_135];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 21 26) :
    Win n k (add45 z (1,4)) (add45 z (-2,3)) z := by
  have h : lane104_917∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_917 := by simp [room96,lane104_917];omega
  have A : 2*z.2+lane104_917.g.p≤(k:ℤ) := by simp [lane104_917];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 24) :
    Win n k (add45 z (1,4)) (add45 z (-2,4)) z := by
  have h : lane96_95∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_95 := by simp [room96,lane96_95];omega
  have A : 2*z.2+lane96_95.g.p≤(k:ℤ) := by simp [lane96_95];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 5 20 26) :
    Win n k (add45 z (1,4)) (add45 z (-2,4)) z := by
  have h : lane96_95∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_95 := by simp [room96,lane96_95];omega
  have A : 2*z.2+lane96_95.g.p≤(k:ℤ) := by simp [lane96_95];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 24) :
    Win n k (add45 z (1,4)) (add45 z (-1,5)) z := by
  have h : lane96_293∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_293 := by simp [room96,lane96_293];omega
  have A : 2*z.2+lane96_293.g.p≤(k:ℤ) := by simp [lane96_293];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 5 20 26) :
    Win n k (add45 z (1,4)) (add45 z (-1,5)) z := by
  have h : lane96_293∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_293 := by simp [room96,lane96_293];omega
  have A : 2*z.2+lane96_293.g.p≤(k:ℤ) := by simp [lane96_293];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 0 13 14) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have h : lane96_543∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have A : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 18) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have h : lane96_543∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have A : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 14 16) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have h : lane96_537∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have A : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 20) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have h : lane96_537∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have A : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 18) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 20) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 18) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have h : lane104_529∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_529 := by simp [room96,lane104_529];omega
  have A : 2*z.2+lane104_529.g.p≤(k:ℤ) := by simp [lane104_529];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (2,2)) (add45 z (-2,1)) z := by
  have h : lane96_123∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_123 := by simp [room96,lane96_123];omega
  have A : 2*z.2+lane96_123.g.p≤(k:ℤ) := by simp [lane96_123];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 20) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 20) :
    Win n k (add45 z (2,2)) (add45 z (-1,2)) z := by
  have h : lane96_225∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_225 := by simp [room96,lane96_225];omega
  have A : 2*z.2+lane96_225.g.p≤(k:ℤ) := by simp [lane96_225];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (2,2)) (add45 z (-1,2)) z := by
  have h : lane96_225∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_225 := by simp [room96,lane96_225];omega
  have A : 2*z.2+lane96_225.g.p≤(k:ℤ) := by simp [lane96_225];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 18) :
    Win n k (add45 z (2,2)) (add45 z (-1,3)) z := by
  have h : lane104_519∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_519 := by simp [room96,lane104_519];omega
  have A : 2*z.2+lane104_519.g.p≤(k:ℤ) := by simp [lane104_519];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 20) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have h : lane96_255∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have A : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have h : lane96_255∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have A : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_62 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 24) :
    Win n k (add45 z (2,3)) (add45 z (-3,4)) z := by
  have h : lane96_577∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_577 := by simp [room96,lane96_577];omega
  have A : 2*z.2+lane96_577.g.p≤(k:ℤ) := by simp [lane96_577];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_63 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 22) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have h : lane96_583∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have A : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_64 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 24) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have h : lane96_583∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have A : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_65 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 21 24) :
    Win n k (add45 z (2,3)) (add45 z (-1,2)) z := by
  have h : lane104_345∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_345 := by simp [room96,lane104_345];omega
  have A : 2*z.2+lane104_345.g.p≤(k:ℤ) := by simp [lane104_345];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_66 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 22) :
    Win n k (add45 z (2,3)) (add45 z (-1,3)) z := by
  have h : lane96_211∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_211 := by simp [room96,lane96_211];omega
  have A : 2*z.2+lane96_211.g.p≤(k:ℤ) := by simp [lane96_211];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_67 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 21 26) :
    Win n k (add45 z (2,4)) (add45 z (-2,3)) z := by
  have h : lane96_183∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_183 := by simp [room96,lane96_183];omega
  have A : 2*z.2+lane96_183.g.p≤(k:ℤ) := by simp [lane96_183];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_68 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 3 22 26) :
    Win n k (add45 z (2,4)) (add45 z (-1,3)) z := by
  have h : lane104_459∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_459 := by simp [room96,lane104_459];omega
  have A : 2*z.2+lane104_459.g.p≤(k:ℤ) := by simp [lane104_459];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_69 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 24) :
    Win n k (add45 z (2,4)) (add45 z (-1,4)) z := by
  have h : lane96_185∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_185 := by simp [room96,lane96_185];omega
  have A : 2*z.2+lane96_185.g.p≤(k:ℤ) := by simp [lane96_185];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_70 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 21 26) :
    Win n k (add45 z (2,4)) (add45 z (-1,4)) z := by
  have h : lane96_185∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_185 := by simp [room96,lane96_185];omega
  have A : 2*z.2+lane96_185.g.p≤(k:ℤ) := by simp [lane96_185];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_71 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 16 16) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have h : lane96_539∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have A : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_72 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 18 18) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have h : lane96_539∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have A : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_73 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 18) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have h : lane96_603∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have A : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_74 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 20) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have h : lane96_603∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have A : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_75 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 18) :
    Win n k (add45 z (3,1)) (add45 z (2,1)) z := by
  have h : lane96_257∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_257 := by simp [room96,lane96_257];omega
  have A : 2*z.2+lane96_257.g.p≤(k:ℤ) := by simp [lane96_257];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_76 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 20) :
    Win n k (add45 z (3,1)) (add45 z (2,1)) z := by
  have h : lane96_257∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_257 := by simp [room96,lane96_257];omega
  have A : 2*z.2+lane96_257.g.p≤(k:ℤ) := by simp [lane96_257];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_77 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 20 22) :
    Win n k (add45 z (3,2)) (add45 z (-3,-1)) z := by
  have h : lane96_779∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_779 := by simp [room96,lane96_779];omega
  have A : 2*z.2+lane96_779.g.p≤(k:ℤ) := by simp [lane96_779];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_78 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 20) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have h : lane96_561∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have A : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_79 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 20 22) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have h : lane96_561∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have A : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_80 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 20) :
    Win n k (add45 z (3,2)) (add45 z (-1,2)) z := by
  have h : lane96_131∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_131 := by simp [room96,lane96_131];omega
  have A : 2*z.2+lane96_131.g.p≤(k:ℤ) := by simp [lane96_131];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_81 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (3,3)) (add45 z (-2,4)) z := by
  have h : lane96_591∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_591 := by simp [room96,lane96_591];omega
  have A : 2*z.2+lane96_591.g.p≤(k:ℤ) := by simp [lane96_591];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_82 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 21 24) :
    Win n k (add45 z (3,3)) (add45 z (-2,4)) z := by
  have h : lane96_591∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_591 := by simp [room96,lane96_591];omega
  have A : 2*z.2+lane96_591.g.p≤(k:ℤ) := by simp [lane96_591];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_83 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 22) :
    Win n k (add45 z (3,3)) (add45 z (-1,5)) z := by
  have h : lane96_601∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_601 := by simp [room96,lane96_601];omega
  have A : 2*z.2+lane96_601.g.p≤(k:ℤ) := by simp [lane96_601];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_84 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 21 24) :
    Win n k (add45 z (3,3)) (add45 z (-1,5)) z := by
  have h : lane96_601∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_601 := by simp [room96,lane96_601];omega
  have A : 2*z.2+lane96_601.g.p≤(k:ℤ) := by simp [lane96_601];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_85 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 3 22 26) :
    Win n k (add45 z (3,4)) (add45 z (-3,1)) z := by
  have h : lane96_5∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_5 := by simp [room96,lane96_5];omega
  have A : 2*z.2+lane96_5.g.p≤(k:ℤ) := by simp [lane96_5];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_86 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 3 22 26) :
    Win n k (add45 z (3,4)) (add45 z (-1,3)) z := by
  have h : lane96_273∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_273 := by simp [room96,lane96_273];omega
  have A : 2*z.2+lane96_273.g.p≤(k:ℤ) := by simp [lane96_273];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_87 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 16 16) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have h : lane96_547∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have A : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_88 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 18 18) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have h : lane96_547∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have A : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_89 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 (-1) 20 20) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have h : lane96_547∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have A : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_90 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 (-1) 20 20) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have h : lane96_611∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have A : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_91 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 0 21 22) :
    Win n k (add45 z (4,2)) (add45 z (-2,-1)) z := by
  have h : lane96_791∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_791 := by simp [room96,lane96_791];omega
  have A : 2*z.2+lane96_791.g.p≤(k:ℤ) := by simp [lane96_791];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_92 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 20) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have h : lane96_565∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have A : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_93 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 0 21 22) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have h : lane96_565∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have A : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_94 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 0 21 22) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have h : lane96_609∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have A : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_95 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 20 22) :
    Win n k (add45 z (4,3)) (add45 z (-1,4)) z := by
  have h : lane96_599∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_599 := by simp [room96,lane96_599];omega
  have A : 2*z.2+lane96_599.g.p≤(k:ℤ) := by simp [lane96_599];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_96 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 1 22 24) :
    Win n k (add45 z (4,3)) (add45 z (-1,4)) z := by
  have h : lane96_599∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_599 := by simp [room96,lane96_599];omega
  have A : 2*z.2+lane96_599.g.p≤(k:ℤ) := by simp [lane96_599];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_97 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 2 23 26) :
    Win n k (add45 z (4,4)) (add45 z (-2,1)) z := by
  have h : lane96_789∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_789 := by simp [room96,lane96_789];omega
  have A : 2*z.2+lane96_789.g.p≤(k:ℤ) := by simp [lane96_789];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_98 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 16 23) :
    Win n k (add45 z (-1,2)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(-1,5))
      (u:=(-1,2)) (v:=(-5,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (-5,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,2)=(-1,2) := by decide
      have q : add45 (1,0) (-6,1)=(-5,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_12 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,2)=(-1,2) := by decide
      have q : add45 (-1,0) (-4,1)=(-5,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_5 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (-5,2)=(-5,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,3)=(-1,2) := by decide
      have q : add45 (1,-1) (-6,2)=(-5,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_17 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have q : add45 (-1,-1) (-4,2)=(-5,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_99 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 17 25) :
    Win n k (add45 z (-1,3)) (add45 z (-1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(-1,6))
      (u:=(-1,3)) (v:=(-5,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,3) (-5,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_1 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,3)=(-1,3) := by decide
      have q : add45 (1,0) (-6,2)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_17 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,3)=(-1,3) := by decide
      have q : add45 (-1,0) (-4,2)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_3 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,2)=(-1,3) := by decide
      have q : add45 (0,1) (-5,1)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_9 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,4)=(-1,3) := by decide
      have q : add45 (0,-1) (-5,3)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_0 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,2)=(-1,3) := by decide
      have q : add45 (1,1) (-6,1)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_2 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,4)=(-1,3) := by decide
      have q : add45 (1,-1) (-6,3)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_12 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,2)=(-1,3) := by decide
      have q : add45 (-1,1) (-4,1)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_24 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (0,4)=(-1,3) := by decide
      have q : add45 (-1,-1) (-4,3)=(-5,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_100 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 15 21) :
    Win n k (add45 z (0,2)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(-1,4))
      (u:=(1,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-1,4)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_16 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_40 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_22 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_101 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 16 23) :
    Win n k (add45 z (0,3)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(-1,5))
      (u:=(0,3)) (v:=(-2,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-2,4)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_6 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-3,4)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_38 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,3)=(0,3) := by decide
      have q : add45 (-1,0) (-1,4)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_14 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,2)=(0,3) := by decide
      have q : add45 (0,1) (-2,3)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_25 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,4)=(0,3) := by decide
      have q : add45 (0,-1) (-2,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_10 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,4)=(0,3) := by decide
      have q : add45 (1,-1) (-3,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_31 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,2)=(0,3) := by decide
      have q : add45 (-1,1) (-1,3)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_45 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,4)=(0,3) := by decide
      have q : add45 (-1,-1) (-1,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_102 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 18 25) :
    Win n k (add45 z (0,3)) (add45 z (0,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(0,6))
      (u:=(0,3)) (v:=(-2,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-2,4)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_7 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-3,4)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_39 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,3)=(0,3) := by decide
      have q : add45 (-1,0) (-1,4)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_15 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,2)=(0,3) := by decide
      have q : add45 (0,1) (-2,3)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_26 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,4)=(0,3) := by decide
      have q : add45 (0,-1) (-2,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_11 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,4)=(0,3) := by decide
      have q : add45 (1,-1) (-3,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_32 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,2)=(0,3) := by decide
      have q : add45 (-1,1) (-1,3)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_46 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,4)=(0,3) := by decide
      have q : add45 (-1,-1) (-1,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_103 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 25) :
    Win n k (add45 z (0,3)) (add45 z (1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(1,6))
      (u:=(0,3)) (v:=(-4,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-4,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_4 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-5,1)=(-4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_33 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,3)=(0,3) := by decide
      have q : add45 (-1,0) (-3,1)=(-4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_23 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,4)=(0,3) := by decide
      have q : add45 (0,-1) (-4,2)=(-4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_8 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,4)=(0,3) := by decide
      have q : add45 (1,-1) (-5,2)=(-4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_41 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,4)=(0,3) := by decide
      have q : add45 (-1,-1) (-3,2)=(-4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_104 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 21) :
    Win n k (add45 z (1,2)) (add45 z (-2,1)) z := by
  have h : lane104_251∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_251 := by simp [room96,lane104_251];omega
  have A : 2*z.2+lane104_251.g.p≤(k:ℤ) := by simp [lane104_251];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_105 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 21) :
    Win n k (add45 z (1,2)) (add45 z (-2,4)) z := by
  have h : lane104_977∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_977 := by simp [room96,lane104_977];omega
  have A : 2*z.2+lane104_977.g.p≤(k:ℤ) := by simp [lane104_977];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_106 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 23) :
    Win n k (add45 z (1,2)) (add45 z (-2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(-2,5))
      (u:=(1,2)) (v:=(-3,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-3,4)=[(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_56 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (-2,4)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_34 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-3,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_18 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-4,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_52 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,1)=(1,2) := by decide
      have q : add45 (-1,1) (-2,3)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_64 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,3)=(1,2) := by decide
      have q : add45 (-1,-1) (-2,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_107 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 23) :
    Win n k (add45 z (1,2)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(1,5))
      (u:=(1,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-1,3)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_15 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_39 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_21 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_108 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 23) :
    Win n k (add45 z (1,2)) (add45 z (2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(2,5))
      (u:=(1,2)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_37 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_20 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_109 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 23) :
    Win n k (add45 z (1,3)) (add45 z (-3,1)) z := by
  have h : lane96_427∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_427 := by simp [room96,lane96_427];omega
  have A : 2*z.2+lane96_427.g.p≤(k:ℤ) := by simp [lane96_427];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_110 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 25) :
    Win n k (add45 z (1,3)) (add45 z (1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(1,6))
      (u:=(1,3)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_21 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,3)=(1,3) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_32 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,2)=(1,3) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_46 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_15 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,2)=(1,3) := by decide
      have q : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_26 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,4)=(1,3) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_111 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 25) :
    Win n k (add45 z (1,3)) (add45 z (2,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(2,6))
      (u:=(1,3)) (v:=(-2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (-2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_19 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,3)=(1,3) := by decide
      have q : add45 (1,0) (-3,2)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_65 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,3)=(1,3) := by decide
      have q : add45 (-1,0) (-1,2)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_29 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,2)=(1,3) := by decide
      have q : add45 (0,1) (-2,1)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_42 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (-2,3)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_13 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,2)=(1,3) := by decide
      have q : add45 (1,1) (-3,1)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_68 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,4)=(1,3) := by decide
      have q : add45 (-1,-1) (-1,3)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_112 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 19 25) :
    Win n k (add45 z (1,4)) (add45 z (-2,3)) z := by
  have h : lane104_917∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_917 := by simp [room96,lane104_917];omega
  have A : 2*z.2+lane104_917.g.p≤(k:ℤ) := by simp [lane104_917];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_113 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 (-1) 14 15) :
    Win n k (add45 z (2,-1)) (add45 z (-2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-2,1))
      (u:=(3,0)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,0) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_47 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,0)=(3,0) := by decide
      have q : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_49 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,1)=(3,0) := by decide
      have q : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_87 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,1)=(3,0) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_114 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 16 17) :
    Win n k (add45 z (2,-1)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-1,2))
      (u:=(2,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-1,2)=[(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_53 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_115 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 19) :
    Win n k (add45 z (2,0)) (add45 z (-5,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-5,3))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_72 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,0)=(2,0) := by decide
      have q : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_50 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_116 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 16 17) :
    Win n k (add45 z (2,0)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-1,2))
      (u:=(2,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_59 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_30 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_117 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 19) :
    Win n k (add45 z (2,0)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-1,3))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_72 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,0)=(2,0) := by decide
      have q : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_50 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_118 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 21) :
    Win n k (add45 z (2,1)) (add45 z (-5,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-5,4))
      (u:=(2,1)) (v:=(-3,2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-3,2)=[(0,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_48 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (-3,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_27 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-4,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_72 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,0)=(2,1) := by decide
      have q : add45 (-1,1) (-2,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_79 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,2)=(2,1) := by decide
      have q : add45 (-1,-1) (-2,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_119 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 19) :
    Win n k (add45 z (2,1)) (add45 z (-2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-2,-1))
      (u:=(2,1)) (v:=(-2,1)) (f₀:=(1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-2,1)=[(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_28 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_80 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,2)=(2,1) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_120 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 19) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_121 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 19) :
    Win n k (add45 z (2,1)) (add45 z (-1,2)) z := by
  have h : lane96_235∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_235 := by simp [room96,lane96_235];omega
  have A : 2*z.2+lane96_235.g.p≤(k:ℤ) := by simp [lane96_235];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_122 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 21) :
    Win n k (add45 z (2,1)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-1,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_55 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,2)=(3,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_73 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,1)=(3,2) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_83 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_51 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,1)=(3,2) := by decide
      have q : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_63 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,3)=(3,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_123 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 19) :
    Win n k (add45 z (2,1)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(1,3))
      (u:=(2,1)) (v:=(1,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (1,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_75 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,1)=(2,1) := by decide
      have q : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_60 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_124 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 21) :
    Win n k (add45 z (2,1)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(1,3))
      (u:=(2,1)) (v:=(1,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (1,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_76 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,1)=(2,1) := by decide
      have q : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_61 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_125 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 21) :
    Win n k (add45 z (2,2)) (add45 z (-1,3)) z := by
  have h : lane96_229∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_229 := by simp [room96,lane96_229];omega
  have A : 2*z.2+lane96_229.g.p≤(k:ℤ) := by simp [lane96_229];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_126 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 21) :
    Win n k (add45 z (2,2)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(-1,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_55 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,2)=(3,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_73 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,1)=(3,2) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_83 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_51 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,1)=(3,2) := by decide
      have q : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_63 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,3)=(3,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_127 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 23) :
    Win n k (add45 z (2,2)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(-1,5))
      (u:=(2,2)) (v:=(-3,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,2) (-3,3)=[(1,0),(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_27 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,2)=(2,2) := by decide
      have q : add45 (1,0) (-4,3)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_79 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,2)=(2,2) := by decide
      have q : add45 (-1,0) (-2,3)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_50 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,1)=(2,2) := by decide
      have q : add45 (0,1) (-3,2)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_62 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,3)=(2,2) := by decide
      have q : add45 (0,-1) (-3,4)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_82 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,3)=(2,2) := by decide
      have q : add45 (-1,-1) (-2,4)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_128 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 21) :
    Win n k (add45 z (2,2)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(1,4))
      (u:=(2,2)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,2) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_66 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,3)=(2,2) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_35 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,3)=(2,2) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_129 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 23) :
    Win n k (add45 z (2,3)) (add45 z (-2,1)) z := by
  have h : lane104_103∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_103 := by simp [room96,lane104_103];omega
  have A : 2*z.2+lane104_103.g.p≤(k:ℤ) := by simp [lane104_103];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_130 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 23) :
    Win n k (add45 z (2,3)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(1,5))
      (u:=(2,3)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,3) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_35 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,3)=(2,3) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_57 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,2)=(2,3) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_69 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,4)=(2,3) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_43 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,4)=(2,3) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_131 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 25) :
    Win n k (add45 z (2,3)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(1,5))
      (u:=(2,3)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,3) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_36 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,3)=(2,3) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_58 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,2)=(2,3) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_70 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,4)=(2,3) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_44 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,4)=(2,3) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_132 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 20 25) :
    Win n k (add45 z (2,4)) (add45 z (-1,3)) z := by
  have h : lane104_459∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_459 := by simp [room96,lane104_459];omega
  have A : 2*z.2+lane104_459.g.p≤(k:ℤ) := by simp [lane104_459];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData0_133 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 18 19) :
    Win n k (add45 z (3,0)) (add45 z (-4,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(-4,3))
      (u:=(3,0)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,0) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_48 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,0)=(3,0) := by decide
      have q : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_50 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,1)=(3,0) := by decide
      have q : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_89 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,1)=(3,0) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_134 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 19) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have h : lane96_603∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have A : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_135 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 21) :
    Win n k (add45 z (3,1)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(1,2))
      (u:=(3,1)) (v:=(-2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,1) (-2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_50 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,1)=(3,1) := by decide
      have q : add45 (1,0) (-3,2)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_89 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (4,1)=(3,1) := by decide
      have q : add45 (-1,0) (-1,2)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_72 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,0)=(3,1) := by decide
      have q : add45 (0,1) (-2,1)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_79 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,2)=(3,1) := by decide
      have q : add45 (0,-1) (-2,3)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_48 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,0)=(3,1) := by decide
      have q : add45 (1,1) (-3,1)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_93 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,2)=(3,1) := by decide
      have q : add45 (-1,-1) (-1,3)=(-2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_136 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 21) :
    Win n k (add45 z (3,1)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(2,3))
      (u:=(3,1)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,1) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_90 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (4,1)=(3,1) := by decide
      have q : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_61 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,2)=(3,1) := by decide
      have q : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_94 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,2)=(3,1) := by decide
      have q : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_137 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 20 23) :
    Win n k (add45 z (3,2)) (add45 z (-4,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(-4,5))
      (u:=(3,2)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (-2,3)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_93 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (4,2)=(3,2) := by decide
      have q : add45 (-1,0) (-1,3)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_82 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (-2,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_50 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,1)=(3,2) := by decide
      have q : add45 (1,1) (-3,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_62 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,3)=(3,2) := by decide
      have q : add45 (1,-1) (-3,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_89 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (4,1)=(3,2) := by decide
      have q : add45 (-1,1) (-1,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_96 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,3)=(3,2) := by decide
      have q : add45 (-1,-1) (-1,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_138 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 20 23) :
    Win n k (add45 z (3,2)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(2,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_56 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,2)=(3,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_74 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,1)=(3,2) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_84 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_52 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,1)=(3,2) := by decide
      have q : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_64 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,3)=(3,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_139 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 21 25) :
    Win n k (add45 z (3,3)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,3)) (q:=(1,4))
      (u:=(3,3)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,3) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_86 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,4)=(3,3) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_54 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,2)=(3,3) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_67 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,4)=(3,3) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_140 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 21 25) :
    Win n k (add45 z (3,3)) (add45 z (2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,3)) (q:=(2,5))
      (u:=(3,3)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,3) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_86 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,4)=(3,3) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_54 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,2)=(3,3) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_67 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,4)=(3,3) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_141 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 (-1) 20 21) :
    Win n k (add45 z (4,1)) (add45 z (-3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(-3,4))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_93 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (4,2)=(4,1) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_72 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (3,0)=(4,1) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_79 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (3,2)=(4,1) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_142 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 18 19) :
    Win n k (add45 z (4,1)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(1,2))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_92 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (4,2)=(4,1) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_71 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (3,0)=(4,1) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_78 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (3,2)=(4,1) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_143 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 0 21 23) :
    Win n k (add45 z (4,2)) (add45 z (-3,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,2)) (q:=(-3,5))
      (u:=(4,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (4,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_79 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (3,2)=(4,2) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_89 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (4,1)=(4,2) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_96 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (4,3)=(4,2) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_82 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (3,3)=(4,2) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_144 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 21) :
    Win n k (add45 z (4,2)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,2)) (q:=(1,3))
      (u:=(4,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (4,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_78 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (3,2)=(4,2) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_88 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (4,1)=(4,2) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_95 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (4,3)=(4,2) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_81 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (3,3)=(4,2) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_145 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 0 21 23) :
    Win n k (add45 z (4,2)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,2)) (q:=(2,3))
      (u:=(4,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (4,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_79 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (3,2)=(4,2) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_89 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (4,1)=(4,2) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_96 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (4,3)=(4,2) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_82 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (3,3)=(4,2) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_146 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 1 22 25) :
    Win n k (add45 z (4,3)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,3)) (q:=(2,4))
      (u:=(4,3)) (v:=(-2,0)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (4,3) (-2,0)=[(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_91 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (4,2)=(4,3) := by decide
      have q : add45 (0,1) (-2,-1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_97 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (4,4)=(4,3) := by decide
      have q : add45 (0,-1) (-2,1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_77 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (3,2)=(4,3) := by decide
      have q : add45 (1,1) (-3,-1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_85 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (3,4)=(4,3) := by decide
      have q : add45 (1,-1) (-3,1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_147 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 16 22) :
    Win n k (add45 z (0,2)) (add45 z (0,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(0,4))
      (u:=(1,2)) (v:=(0,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (0,4)=[(1,0),(-1,0),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_100 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-1,4)=(0,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_128 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (1,4)=(0,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_101 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-1,5)=(0,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_123 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,1)=(1,2) := by decide
      have q : add45 (-1,1) (1,3)=(0,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_130 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,3)=(1,2) := by decide
      have q : add45 (-1,-1) (1,5)=(0,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_148 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 17 24) :
    Win n k (add45 z (0,3)) (add45 z (0,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(0,5))
      (u:=(0,2)) (v:=(0,5)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (0,5)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_98 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,2)=(0,2) := by decide
      have q : add45 (1,0) (-1,5)=(0,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_107 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,2)=(0,2) := by decide
      have q : add45 (-1,0) (1,5)=(0,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_102 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (0,6)=(0,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_99 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (-1,6)=(0,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_110 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (1,6)=(0,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_149 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 24) :
    Win n k (add45 z (1,2)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(1,5))
      (u:=(0,2)) (v:=(1,5)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (1,5)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_108 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,2)=(0,2) := by decide
      have q : add45 (-1,0) (2,5)=(1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_103 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (1,6)=(1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_111 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (2,6)=(1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_150 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 18 24) :
    Win n k (add45 z (1,3)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(1,5))
      (u:=(0,2)) (v:=(1,5)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (1,5)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_108 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,2)=(0,2) := by decide
      have q : add45 (-1,0) (2,5)=(1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_103 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (1,6)=(1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_111 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (2,6)=(1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_151 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 20) :
    Win n k (add45 z (2,0)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(2,3))
      (u:=(2,0)) (v:=(-1,3)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-1,3)=[(0,1),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_114 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,-1)=(2,0) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_122 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_152 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 20) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_153 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 20) :
    Win n k (add45 z (2,1)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(2,3))
      (u:=(2,1)) (v:=(-1,3)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-1,3)=[(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_116 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_126 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_105 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_154 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 22) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_155 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 22) :
    Win n k (add45 z (2,2)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(2,4))
      (u:=(2,2)) (v:=(-2,0)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,2) (-2,0)=[(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_119 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,1)=(2,2) := by decide
      have q : add45 (0,1) (-2,-1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_129 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,3)=(2,2) := by decide
      have q : add45 (0,-1) (-2,1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_109 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,3)=(2,2) := by decide
      have q : add45 (1,-1) (-3,1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_156 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 24) :
    Win n k (add45 z (2,2)) (add45 z (2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(2,5))
      (u:=(2,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,2) (1,4)=[(-1,0),(0,1),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_138 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,2)=(2,2) := by decide
      have q : add45 (-1,0) (2,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_124 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,1)=(2,2) := by decide
      have q : add45 (0,1) (1,3)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_131 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,3)=(2,2) := by decide
      have q : add45 (0,-1) (1,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_136 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,1)=(2,2) := by decide
      have q : add45 (-1,1) (2,3)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_140 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,3)=(2,2) := by decide
      have q : add45 (-1,-1) (2,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_157 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 19 24) :
    Win n k (add45 z (2,3)) (add45 z (2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(2,5))
      (u:=(2,3)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,3) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_132 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,4)=(2,3) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_104 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,2)=(2,3) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_112 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,4)=(2,3) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_158 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 16 18) :
    Win n k (add45 z (3,0)) (add45 z (-1,2)) z := by
  have h : lane96_541∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_541 := by simp [room96,lane96_541];omega
  have A : 2*z.2+lane96_541.g.p≤(k:ℤ) := by simp [lane96_541];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData0_159 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 16 18) :
    Win n k (add45 z (3,0)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(1,2))
      (u:=(3,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,0) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_134 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,1)=(3,0) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_113 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,-1)=(3,0) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_120 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,1)=(3,0) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_160 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 20) :
    Win n k (add45 z (3,1)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(1,3))
      (u:=(3,1)) (v:=(0,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,1) (0,2)=[(1,0),(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_121 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,1)=(3,1) := by decide
      have q : add45 (1,0) (-1,2)=(0,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_142 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (4,1)=(3,1) := by decide
      have q : add45 (-1,0) (1,2)=(0,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_125 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,2)=(3,1) := by decide
      have q : add45 (1,-1) (-1,3)=(0,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_144 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,2)=(3,1) := by decide
      have q : add45 (-1,-1) (1,3)=(0,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_161 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 19 22) :
    Win n k (add45 z (3,1)) (add45 z (3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(3,4))
      (u:=(3,1)) (v:=(-4,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,1) (-4,4)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_118 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,1)=(3,1) := by decide
      have q : add45 (1,0) (-5,4)=(-4,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_141 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (4,1)=(3,1) := by decide
      have q : add45 (-1,0) (-3,4)=(-4,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_133 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,0)=(3,1) := by decide
      have q : add45 (0,1) (-4,3)=(-4,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_137 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,2)=(3,1) := by decide
      have q : add45 (0,-1) (-4,5)=(-4,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_115 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,0)=(3,1) := by decide
      have q : add45 (1,1) (-5,3)=(-4,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_143 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,2)=(3,1) := by decide
      have q : add45 (-1,-1) (-3,5)=(-4,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_162 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 22) :
    Win n k (add45 z (3,2)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(-1,4))
      (u:=(2,1)) (v:=(-1,4)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-1,4)=[(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_117 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_127 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_106 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_163 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 20 24) :
    Win n k (add45 z (3,2)) (add45 z (3,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(3,5))
      (u:=(3,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (1,3)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_145 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (4,2)=(3,2) := by decide
      have q : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_135 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,1)=(3,2) := by decide
      have q : add45 (0,1) (1,2)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_139 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_146 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (4,3)=(3,2) := by decide
      have q : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_164 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 15 19) :
    Win n k (add45 z (2,0)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(1,2))
      (u:=(2,0)) (v:=(0,2)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (0,2)=[(-1,0),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_159 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,0)=(2,0) := by decide
      have q : add45 (-1,0) (1,2)=(0,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_160 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,1)=(2,0) := by decide
      have q : add45 (-1,-1) (1,3)=(0,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_165 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 17 23) :
    Win n k (add45 z (2,2)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(1,4))
      (u:=(1,2)) (v:=(1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (1,4)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_147 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (0,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_155 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (2,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_150 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (1,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_148 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (0,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_153 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,1)=(1,2) := by decide
      have q : add45 (-1,1) (2,3)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_157 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,3)=(1,2) := by decide
      have q : add45 (-1,-1) (2,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_166 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 17 21) :
    Win n k (add45 z (3,1)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(2,3))
      (u:=(3,1)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,1) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_152 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,1)=(3,1) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_158 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,0)=(3,1) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_162 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,2)=(3,1) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_154 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,2)=(3,1) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_167 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 18 23) :
    Win n k (add45 z (3,2)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(2,4))
      (u:=(2,1)) (v:=(2,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (2,4)=[(-1,0),(0,1),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_161 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,1)=(2,1) := by decide
      have q : add45 (-1,0) (3,4)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_151 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (2,3)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_156 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (2,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_149 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (1,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_163 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,2)=(2,1) := by decide
      have q : add45 (-1,-1) (3,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData0_168 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 22) :
    Win n k (add45 z (2,0)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(1,3))
      (u:=(2,1)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (1,3)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_166 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,1)=(2,1) := by decide
      have q : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_164 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (1,2)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_165 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData0_167 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,2)=(2,1) := by decide
      have q : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem diagHub106_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 16 22) :
    Win n k (add45 z (2,0)) (add45 z (1,3)) z :=
  flankNode106_DiagData0_168 fit

#print axioms diagHub106_0
end OMA.S_oeis_a225551.SolUpper106
