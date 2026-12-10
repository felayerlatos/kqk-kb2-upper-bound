import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_21_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-4,2)) (add45 z (1,2)) z := by
  have h : lane96_262∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_262 := by simp [room96,lane96_262];omega
  have A : 2*z.2+lane96_262.g.p≤(k:ℤ) := by simp [lane96_262];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (-4,3)) (add45 z (1,3)) z := by
  have h : lane96_280∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_280 := by simp [room96,lane96_280];omega
  have A : 2*z.2+lane96_280.g.p≤(k:ℤ) := by simp [lane96_280];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 8 9 11) :
    Win n k (add45 z (-3,1)) (add45 z (2,1)) z := by
  have h : lane96_240∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_240 := by simp [room96,lane96_240];omega
  have A : 2*z.2+lane96_240.g.p≤(k:ℤ) := by simp [lane96_240];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-3,3)) (add45 z (2,3)) z := by
  have h : lane96_278∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_278 := by simp [room96,lane96_278];omega
  have A : 2*z.2+lane96_278.g.p≤(k:ℤ) := by simp [lane96_278];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 7 10 11) :
    Win n k (add45 z (-2,1)) (add45 z (3,1)) z := by
  have h : lane96_258∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_258 := by simp [room96,lane96_258];omega
  have A : 2*z.2+lane96_258.g.p≤(k:ℤ) := by simp [lane96_258];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (-2,2)) (add45 z (3,2)) z := by
  have h : lane96_238∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_238 := by simp [room96,lane96_238];omega
  have A : 2*z.2+lane96_238.g.p≤(k:ℤ) := by simp [lane96_238];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (1,2)) z := by
  have h : lane96_208∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_208 := by simp [room96,lane96_208];omega
  have A : 2*z.2+lane96_208.g.p≤(k:ℤ) := by simp [lane96_208];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (3,2)) z := by
  have h : lane96_132∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_132 := by simp [room96,lane96_132];omega
  have A : 2*z.2+lane96_132.g.p≤(k:ℤ) := by simp [lane96_132];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (4,2)) z := by
  have h : lane96_780∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_780 := by simp [room96,lane96_780];omega
  have A : 2*z.2+lane96_780.g.p≤(k:ℤ) := by simp [lane96_780];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_21_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (2,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,3)) (q:=(2,2))
      (u:=(-3,2)) (v:=(2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,2) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_21_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-4,2)=(-3,2) := by decide
      have q : add45 (1,0) (1,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_21_5 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-2,2)=(-3,2) := by decide
      have q : add45 (-1,0) (3,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_21_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-3,1)=(-3,2) := by decide
      have q : add45 (0,1) (2,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_21_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-3,3)=(-3,2) := by decide
      have q : add45 (0,-1) (2,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_21_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-4,3)=(-3,2) := by decide
      have q : add45 (1,-1) (1,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_21_4 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,1)=(-3,2) := by decide
      have q : add45 (-1,1) (3,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_2_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (1,2)) z :=
  flankNode106_21_6 fit

#print axioms northHub106_2_1_1
theorem northHub106_2_1_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (2,2)) z :=
  flankNode106_21_9 fit

#print axioms northHub106_2_1_2
theorem northHub106_2_1_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (3,2)) z :=
  flankNode106_21_7 fit

#print axioms northHub106_2_1_3
theorem northHub106_2_1_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-2,3)) (add45 z (4,2)) z :=
  flankNode106_21_8 fit

#print axioms northHub106_2_1_4
end OMA.S_oeis_a225551.SolUpper106
