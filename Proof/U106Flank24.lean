import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_24_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-1,3)) (add45 z (1,2)) z := by
  have h : lane96_452∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_452 := by simp [room96,lane96_452];omega
  have A : 2*z.2+lane96_452.g.p≤(k:ℤ) := by simp [lane96_452];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (-1,4)) (add45 z (1,3)) z := by
  have h : lane96_222∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_222 := by simp [room96,lane96_222];omega
  have A : 2*z.2+lane96_222.g.p≤(k:ℤ) := by simp [lane96_222];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 8 9 11) :
    Win n k (add45 z (0,2)) (add45 z (2,1)) z := by
  have h : lane96_156∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_156 := by simp [room96,lane96_156];omega
  have A : 2*z.2+lane96_156.g.p≤(k:ℤ) := by simp [lane96_156];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (0,4)) (add45 z (2,3)) z := by
  have h : lane96_92∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_92 := by simp [room96,lane96_92];omega
  have A : 2*z.2+lane96_92.g.p≤(k:ℤ) := by simp [lane96_92];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 7 10 11) :
    Win n k (add45 z (1,2)) (add45 z (3,1)) z := by
  have h : lane96_159∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_159 := by simp [room96,lane96_159];omega
  have A : 2*z.2+lane96_159.g.p≤(k:ℤ) := by simp [lane96_159];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (1,2)) z := by
  have h : lane96_33∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_33 := by simp [room96,lane96_33];omega
  have A : 2*z.2+lane96_33.g.p≤(k:ℤ) := by simp [lane96_33];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (1,3)) (add45 z (3,2)) z := by
  have h : lane96_179∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_179 := by simp [room96,lane96_179];omega
  have A : 2*z.2+lane96_179.g.p≤(k:ℤ) := by simp [lane96_179];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (3,2)) z := by
  have h : lane96_179∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_179 := by simp [room96,lane96_179];omega
  have A : 2*z.2+lane96_179.g.p≤(k:ℤ) := by simp [lane96_179];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (4,2)) z := by
  have h : lane96_105∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_105 := by simp [room96,lane96_105];omega
  have A : 2*z.2+lane96_105.g.p≤(k:ℤ) := by simp [lane96_105];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_24_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (2,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(2,2))
      (u:=(0,3)) (v:=(2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_24_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (1,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_24_6 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,3)=(0,3) := by decide
      have q : add45 (-1,0) (3,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_24_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,2)=(0,3) := by decide
      have q : add45 (0,1) (2,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_24_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,4)=(0,3) := by decide
      have q : add45 (0,-1) (2,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_24_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,4)=(0,3) := by decide
      have q : add45 (1,-1) (1,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_24_4 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (1,2)=(0,3) := by decide
      have q : add45 (-1,1) (3,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_2_4_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (1,2)) z :=
  flankNode106_24_5 fit

#print axioms northHub106_2_4_1
theorem northHub106_2_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (2,2)) z :=
  flankNode106_24_9 fit

#print axioms northHub106_2_4_2
theorem northHub106_2_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (3,2)) z :=
  flankNode106_24_7 fit

#print axioms northHub106_2_4_3
theorem northHub106_2_4_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (1,3)) (add45 z (4,2)) z :=
  flankNode106_24_8 fit

#print axioms northHub106_2_4_4
end OMA.S_oeis_a225551.SolUpper106
