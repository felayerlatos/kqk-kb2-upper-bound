import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_23_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-2,2)) (add45 z (1,2)) z := by
  have h : lane96_224∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_224 := by simp [room96,lane96_224];omega
  have A : 2*z.2+lane96_224.g.p≤(k:ℤ) := by simp [lane96_224];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_23_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (-2,3)) (add45 z (1,3)) z := by
  have h : lane96_210∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_210 := by simp [room96,lane96_210];omega
  have A : 2*z.2+lane96_210.g.p≤(k:ℤ) := by simp [lane96_210];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_23_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-1,3)) (add45 z (2,3)) z := by
  have h : lane96_114∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_114 := by simp [room96,lane96_114];omega
  have A : 2*z.2+lane96_114.g.p≤(k:ℤ) := by simp [lane96_114];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_23_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (0,2)) (add45 z (3,2)) z := by
  have h : lane96_68∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_68 := by simp [room96,lane96_68];omega
  have A : 2*z.2+lane96_68.g.p≤(k:ℤ) := by simp [lane96_68];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_23_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (1,2)) z := by
  have h : lane104_52∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_52 := by simp [room96,lane104_52];omega
  have A : 2*z.2+lane104_52.g.p≤(k:ℤ) := by simp [lane104_52];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_23_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (3,2)) z := by
  have h : lane96_16∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_16 := by simp [room96,lane96_16];omega
  have A : 2*z.2+lane96_16.g.p≤(k:ℤ) := by simp [lane96_16];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_23_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (4,2)) z := by
  have h : lane96_80∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_80 := by simp [room96,lane96_80];omega
  have A : 2*z.2+lane96_80.g.p≤(k:ℤ) := by simp [lane96_80];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_23_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (2,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(2,2))
      (u:=(-1,2)) (v:=(2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,2) (2,2)=[(1,0),(-1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_23_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,2)=(-1,2) := by decide
      have q : add45 (1,0) (1,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_23_3 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,2)=(-1,2) := by decide
      have q : add45 (-1,0) (3,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_23_2 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have q : add45 (0,-1) (2,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_23_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-2,3)=(-1,2) := by decide
      have q : add45 (1,-1) (1,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_2_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (1,2)) z :=
  flankNode106_23_4 fit

#print axioms northHub106_2_3_1
theorem northHub106_2_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (2,2)) z :=
  flankNode106_23_7 fit

#print axioms northHub106_2_3_2
theorem northHub106_2_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (3,2)) z :=
  flankNode106_23_5 fit

#print axioms northHub106_2_3_3
theorem northHub106_2_3_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (0,3)) (add45 z (4,2)) z :=
  flankNode106_23_6 fit

#print axioms northHub106_2_3_4
end OMA.S_oeis_a225551.SolUpper106
