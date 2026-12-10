import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_3_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,4)) (add45 z (1,3)) z := by
  have h : lane96_450∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_450 := by simp [room96,lane96_450];omega
  have A : 2*z.2+lane96_450.g.p≤(k:ℤ) := by simp [lane96_450];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,4)) (add45 z (1,3)) z := by
  have h : lane96_222∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_222 := by simp [room96,lane96_222];omega
  have A : 2*z.2+lane96_222.g.p≤(k:ℤ) := by simp [lane96_222];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,4)) (add45 z (2,3)) z := by
  have h : lane96_44∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_44 := by simp [room96,lane96_44];omega
  have A : 2*z.2+lane96_44.g.p≤(k:ℤ) := by simp [lane96_44];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,4)) (add45 z (1,3)) z := by
  have h : lane104_1046∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1046 := by simp [room96,lane104_1046];omega
  have A : 2*z.2+lane104_1046.g.p≤(k:ℤ) := by simp [lane104_1046];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_3_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,4)) (add45 z (2,3)) z := by
  have h : lane96_92∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_92 := by simp [room96,lane96_92];omega
  have A : 2*z.2+lane96_92.g.p≤(k:ℤ) := by simp [lane96_92];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_3_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,4)) (add45 z (2,3)) z := by
  have h : lane104_1049∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1049 := by simp [room96,lane104_1049];omega
  have A : 2*z.2+lane104_1049.g.p≤(k:ℤ) := by simp [lane104_1049];omega
  exact topWin104 N h (by omega) M A K

theorem lipHub107_3_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,4)) (add45 z (1,3)) z :=
  lipNode107_3_0 fit

#print axioms lipHub107_3_1_1
theorem lipHub107_3_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,4)) (add45 z (1,3)) z :=
  lipNode107_3_1 fit

#print axioms lipHub107_3_2_1
theorem lipHub107_3_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,4)) (add45 z (2,3)) z :=
  lipNode107_3_2 fit

#print axioms lipHub107_3_2_2
theorem lipHub107_3_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,4)) (add45 z (1,3)) z :=
  lipNode107_3_3 fit

#print axioms lipHub107_3_3_1
theorem lipHub107_3_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,4)) (add45 z (2,3)) z :=
  lipNode107_3_4 fit

#print axioms lipHub107_3_3_2
theorem lipHub107_3_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,4)) (add45 z (2,3)) z :=
  lipNode107_3_5 fit

#print axioms lipHub107_3_4_2
end OMA.S_oeis_a225551.SolUpper107
