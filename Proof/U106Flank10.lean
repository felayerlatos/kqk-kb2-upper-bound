import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_10_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-3,1)) (add45 z (3,1)) z := by
  have h : lane96_534∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_534 := by simp [room96,lane96_534];omega
  have A : 2*z.2+lane96_534.g.p≤(k:ℤ) := by simp [lane96_534];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (2,1)) z := by
  have h : lane96_596∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_596 := by simp [room96,lane96_596];omega
  have A : 2*z.2+lane96_596.g.p≤(k:ℤ) := by simp [lane96_596];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (3,1)) z := by
  have h : lane96_274∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_274 := by simp [room96,lane96_274];omega
  have A : 2*z.2+lane96_274.g.p≤(k:ℤ) := by simp [lane96_274];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (-3,2)) (add45 z (3,2)) z := by
  have h : lane96_528∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_528 := by simp [room96,lane96_528];omega
  have A : 2*z.2+lane96_528.g.p≤(k:ℤ) := by simp [lane96_528];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-3,3)) (add45 z (1,3)) z := by
  have h : lane96_586∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_586 := by simp [room96,lane96_586];omega
  have A : 2*z.2+lane96_586.g.p≤(k:ℤ) := by simp [lane96_586];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 7 10 11) :
    Win n k (add45 z (-2,1)) (add45 z (2,1)) z := by
  have h : lane96_558∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_558 := by simp [room96,lane96_558];omega
  have A : 2*z.2+lane96_558.g.p≤(k:ℤ) := by simp [lane96_558];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-2,2)) (add45 z (4,2)) z := by
  have h : lane96_570∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_570 := by simp [room96,lane96_570];omega
  have A : 2*z.2+lane96_570.g.p≤(k:ℤ) := by simp [lane96_570];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 9 12 15) :
    Win n k (add45 z (-2,3)) (add45 z (2,3)) z := by
  have h : lane96_556∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_556 := by simp [room96,lane96_556];omega
  have A : 2*z.2+lane96_556.g.p≤(k:ℤ) := by simp [lane96_556];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 9 12 15) :
    Win n k (add45 z (-1,2)) (add45 z (5,2)) z := by
  have h : lane96_522∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_522 := by simp [room96,lane96_522];omega
  have A : 2*z.2+lane96_522.g.p≤(k:ℤ) := by simp [lane96_522];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_10_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (1,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,2)) (q:=(1,1))
      (u:=(-3,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-3,2) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_4 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-3,3)=(-3,2) := by decide
      have q : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_5 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-2,1)=(-3,2) := by decide
      have q : add45 (-1,1) (2,1)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_7 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-2,3)=(-3,2) := by decide
      have q : add45 (-1,-1) (2,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_10_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (4,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,2)) (q:=(4,1))
      (u:=(-2,1)) (v:=(4,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,1) (4,1)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,1)=(-2,1) := by decide
      have q : add45 (1,0) (3,1)=(4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_6 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,2)=(-2,1) := by decide
      have q : add45 (0,-1) (4,2)=(4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_3 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-3,2)=(-2,1) := by decide
      have q : add45 (1,-1) (3,2)=(4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_10_8 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      have q : add45 (-1,-1) (5,2)=(4,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_1_0_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (1,1)) z :=
  flankNode106_10_9 fit

#print axioms northHub106_1_0_1
theorem northHub106_1_0_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (2,1)) z :=
  flankNode106_10_1 fit

#print axioms northHub106_1_0_2
theorem northHub106_1_0_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (3,1)) z :=
  flankNode106_10_2 fit

#print axioms northHub106_1_0_3
theorem northHub106_1_0_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,2)) (add45 z (4,1)) z :=
  flankNode106_10_10 fit

#print axioms northHub106_1_0_4
end OMA.S_oeis_a225551.SolUpper106
