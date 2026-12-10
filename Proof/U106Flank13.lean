import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_13_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (2,1)) z := by
  have h : lane96_156∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_156 := by simp [room96,lane96_156];omega
  have A : 2*z.2+lane96_156.g.p≤(k:ℤ) := by simp [lane96_156];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_13_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (3,1)) z := by
  have h : lane96_64∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_64 := by simp [room96,lane96_64];omega
  have A : 2*z.2+lane96_64.g.p≤(k:ℤ) := by simp [lane96_64];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_13_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (4,1)) z := by
  have h : lane96_82∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_82 := by simp [room96,lane96_82];omega
  have A : 2*z.2+lane96_82.g.p≤(k:ℤ) := by simp [lane96_82];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_13_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (1,3)) (add45 z (1,2)) z := by
  have h : lane96_33∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_33 := by simp [room96,lane96_33];omega
  have A : 2*z.2+lane96_33.g.p≤(k:ℤ) := by simp [lane96_33];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_13_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (2,2)) (add45 z (2,1)) z := by
  have h : lane104_979∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_979 := by simp [room96,lane104_979];omega
  have A : 2*z.2+lane104_979.g.p≤(k:ℤ) := by simp [lane104_979];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_13_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (1,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(1,1))
      (u:=(1,2)) (v:=(1,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (1,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_13_4 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_13_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_1_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (1,1)) z :=
  flankNode106_13_5 fit

#print axioms northHub106_1_3_1
theorem northHub106_1_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (2,1)) z :=
  flankNode106_13_0 fit

#print axioms northHub106_1_3_2
theorem northHub106_1_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (3,1)) z :=
  flankNode106_13_1 fit

#print axioms northHub106_1_3_3
theorem northHub106_1_3_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,2)) (add45 z (4,1)) z :=
  flankNode106_13_2 fit

#print axioms northHub106_1_3_4
end OMA.S_oeis_a225551.SolUpper106
