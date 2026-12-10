import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_1_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,2)) (add45 z (2,1)) z := by
  have h : lane96_76∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_76 := by simp [room96,lane96_76];omega
  have A : 2*z.2+lane96_76.g.p≤(k:ℤ) := by simp [lane96_76];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,2)) (add45 z (2,1)) z := by
  have h : lane96_156∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_156 := by simp [room96,lane96_156];omega
  have A : 2*z.2+lane96_156.g.p≤(k:ℤ) := by simp [lane96_156];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_1_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,2)) (add45 z (3,1)) z := by
  have h : lane96_64∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_64 := by simp [room96,lane96_64];omega
  have A : 2*z.2+lane96_64.g.p≤(k:ℤ) := by simp [lane96_64];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_1_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z := by
  have h : lane104_1067∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1067 := by simp [room96,lane104_1067];omega
  have A : 2*z.2+lane104_1067.g.p≤(k:ℤ) := by simp [lane104_1067];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_1_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,2)) (add45 z (3,1)) z := by
  have h : lane96_159∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_159 := by simp [room96,lane96_159];omega
  have A : 2*z.2+lane96_159.g.p≤(k:ℤ) := by simp [lane96_159];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_1_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,2)) (add45 z (3,1)) z := by
  have h : lane104_1029∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1029 := by simp [room96,lane104_1029];omega
  have A : 2*z.2+lane104_1029.g.p≤(k:ℤ) := by simp [lane104_1029];omega
  exact topWin104 N h (by omega) M A K

theorem lipHub107_1_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,2)) (add45 z (2,1)) z :=
  lipNode107_1_0 fit

#print axioms lipHub107_1_2_2
theorem lipHub107_1_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,2)) (add45 z (2,1)) z :=
  lipNode107_1_1 fit

#print axioms lipHub107_1_3_2
theorem lipHub107_1_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,2)) (add45 z (3,1)) z :=
  lipNode107_1_2 fit

#print axioms lipHub107_1_3_3
theorem lipHub107_1_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z :=
  lipNode107_1_3 fit

#print axioms lipHub107_1_4_2
theorem lipHub107_1_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,2)) (add45 z (3,1)) z :=
  lipNode107_1_4 fit

#print axioms lipHub107_1_4_3
theorem lipHub107_1_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,2)) (add45 z (3,1)) z :=
  lipNode107_1_5 fit

#print axioms lipHub107_1_5_3
end OMA.S_oeis_a225551.SolUpper107
