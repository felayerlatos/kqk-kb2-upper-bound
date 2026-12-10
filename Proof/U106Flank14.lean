import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_14_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (0,3)) (add45 z (1,2)) z := by
  have h : lane104_52∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_52 := by simp [room96,lane104_52];omega
  have A : 2*z.2+lane104_52.g.p≤(k:ℤ) := by simp [lane104_52];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_14_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z := by
  have h : lane104_1067∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1067 := by simp [room96,lane104_1067];omega
  have A : 2*z.2+lane104_1067.g.p≤(k:ℤ) := by simp [lane104_1067];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_14_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z := by
  have h : lane104_1067∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1067 := by simp [room96,lane104_1067];omega
  have A : 2*z.2+lane104_1067.g.p≤(k:ℤ) := by simp [lane104_1067];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_14_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (3,1)) z := by
  have h : lane96_159∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_159 := by simp [room96,lane96_159];omega
  have A : 2*z.2+lane96_159.g.p≤(k:ℤ) := by simp [lane96_159];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_14_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (4,1)) z := by
  have h : lane96_121∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_121 := by simp [room96,lane96_121];omega
  have A : 2*z.2+lane96_121.g.p≤(k:ℤ) := by simp [lane96_121];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_14_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (1,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(1,1))
      (u:=(0,2)) (v:=(1,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (1,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_14_1 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,2)=(0,2) := by decide
      have q : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_14_0 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_1_4_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (1,1)) z :=
  flankNode106_14_5 fit

#print axioms northHub106_1_4_1
theorem northHub106_1_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z :=
  flankNode106_14_2 fit

#print axioms northHub106_1_4_2
theorem northHub106_1_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (3,1)) z :=
  flankNode106_14_3 fit

#print axioms northHub106_1_4_3
theorem northHub106_1_4_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,2)) (add45 z (4,1)) z :=
  flankNode106_14_4 fit

#print axioms northHub106_1_4_4
end OMA.S_oeis_a225551.SolUpper106
