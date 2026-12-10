import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_4_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,5)) (add45 z (1,4)) z := by
  have h : lane104_454∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_454 := by simp [room96,lane104_454];omega
  have A : 2*z.2+lane104_454.g.p≤(k:ℤ) := by simp [lane104_454];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_4_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,5)) (add45 z (1,4)) z := by
  have h : lane96_414∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_414 := by simp [room96,lane96_414];omega
  have A : 2*z.2+lane96_414.g.p≤(k:ℤ) := by simp [lane96_414];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,5)) (add45 z (2,4)) z := by
  have h : lane104_446∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_446 := by simp [room96,lane104_446];omega
  have A : 2*z.2+lane104_446.g.p≤(k:ℤ) := by simp [lane104_446];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,5)) (add45 z (1,4)) z := by
  have h : lane104_1044∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1044 := by simp [room96,lane104_1044];omega
  have A : 2*z.2+lane104_1044.g.p≤(k:ℤ) := by simp [lane104_1044];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_4_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,5)) (add45 z (2,4)) z := by
  have h : lane96_390∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_390 := by simp [room96,lane96_390];omega
  have A : 2*z.2+lane96_390.g.p≤(k:ℤ) := by simp [lane96_390];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_4_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,5)) (add45 z (3,4)) z := by
  have h : lane104_354∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_354 := by simp [room96,lane104_354];omega
  have A : 2*z.2+lane104_354.g.p≤(k:ℤ) := by simp [lane104_354];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_4_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,5)) (add45 z (2,4)) z := by
  have h : lane104_1125∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1125 := by simp [room96,lane104_1125];omega
  have A : 2*z.2+lane104_1125.g.p≤(k:ℤ) := by simp [lane104_1125];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_4_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,5)) (add45 z (3,4)) z := by
  have h : lane96_315∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_315 := by simp [room96,lane96_315];omega
  have A : 2*z.2+lane96_315.g.p≤(k:ℤ) := by simp [lane96_315];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_4_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,5)) (add45 z (3,4)) z := by
  have h : lane104_1053∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1053 := by simp [room96,lane104_1053];omega
  have A : 2*z.2+lane104_1053.g.p≤(k:ℤ) := by simp [lane104_1053];omega
  exact topWin104 N h (by omega) M A K

theorem lipHub107_4_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,5)) (add45 z (1,4)) z :=
  lipNode107_4_0 fit

#print axioms lipHub107_4_1_1
theorem lipHub107_4_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,5)) (add45 z (1,4)) z :=
  lipNode107_4_1 fit

#print axioms lipHub107_4_2_1
theorem lipHub107_4_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,5)) (add45 z (2,4)) z :=
  lipNode107_4_2 fit

#print axioms lipHub107_4_2_2
theorem lipHub107_4_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,5)) (add45 z (1,4)) z :=
  lipNode107_4_3 fit

#print axioms lipHub107_4_3_1
theorem lipHub107_4_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,5)) (add45 z (2,4)) z :=
  lipNode107_4_4 fit

#print axioms lipHub107_4_3_2
theorem lipHub107_4_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,5)) (add45 z (3,4)) z :=
  lipNode107_4_5 fit

#print axioms lipHub107_4_3_3
theorem lipHub107_4_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,5)) (add45 z (2,4)) z :=
  lipNode107_4_6 fit

#print axioms lipHub107_4_4_2
theorem lipHub107_4_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,5)) (add45 z (3,4)) z :=
  lipNode107_4_7 fit

#print axioms lipHub107_4_4_3
theorem lipHub107_4_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,5)) (add45 z (3,4)) z :=
  lipNode107_4_8 fit

#print axioms lipHub107_4_5_3
end OMA.S_oeis_a225551.SolUpper107
