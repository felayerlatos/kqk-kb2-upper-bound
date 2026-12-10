import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_2_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,3)) (add45 z (1,2)) z := by
  have h : lane96_208∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_208 := by simp [room96,lane96_208];omega
  have A : 2*z.2+lane96_208.g.p≤(k:ℤ) := by simp [lane96_208];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,3)) (add45 z (1,2)) z := by
  have h : lane96_452∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_452 := by simp [room96,lane96_452];omega
  have A : 2*z.2+lane96_452.g.p≤(k:ℤ) := by simp [lane96_452];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,3)) (add45 z (1,2)) z := by
  have h : lane104_52∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_52 := by simp [room96,lane104_52];omega
  have A : 2*z.2+lane104_52.g.p≤(k:ℤ) := by simp [lane104_52];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_2_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,3)) (add45 z (3,2)) z := by
  have h : lane96_16∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_16 := by simp [room96,lane96_16];omega
  have A : 2*z.2+lane96_16.g.p≤(k:ℤ) := by simp [lane96_16];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_2_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,3)) (add45 z (3,2)) z := by
  have h : lane96_179∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_179 := by simp [room96,lane96_179];omega
  have A : 2*z.2+lane96_179.g.p≤(k:ℤ) := by simp [lane96_179];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_2_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,3)) (add45 z (3,2)) z := by
  have h : lane104_1027∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1027 := by simp [room96,lane104_1027];omega
  have A : 2*z.2+lane104_1027.g.p≤(k:ℤ) := by simp [lane104_1027];omega
  exact topWin104 N h (by omega) M A K

theorem lipHub107_2_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,3)) (add45 z (1,2)) z :=
  lipNode107_2_0 fit

#print axioms lipHub107_2_1_1
theorem lipHub107_2_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,3)) (add45 z (1,2)) z :=
  lipNode107_2_1 fit

#print axioms lipHub107_2_2_1
theorem lipHub107_2_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,3)) (add45 z (1,2)) z :=
  lipNode107_2_2 fit

#print axioms lipHub107_2_3_1
theorem lipHub107_2_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,3)) (add45 z (3,2)) z :=
  lipNode107_2_3 fit

#print axioms lipHub107_2_3_3
theorem lipHub107_2_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,3)) (add45 z (3,2)) z :=
  lipNode107_2_4 fit

#print axioms lipHub107_2_4_3
theorem lipHub107_2_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,3)) (add45 z (3,2)) z :=
  lipNode107_2_5 fit

#print axioms lipHub107_2_5_3
end OMA.S_oeis_a225551.SolUpper107
