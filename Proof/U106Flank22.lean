import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_22_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-3,2)) (add45 z (1,2)) z := by
  have h : lane96_130∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_130 := by simp [room96,lane96_130];omega
  have A : 2*z.2+lane96_130.g.p≤(k:ℤ) := by simp [lane96_130];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (-3,3)) (add45 z (1,3)) z := by
  have h : lane96_586∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_586 := by simp [room96,lane96_586];omega
  have A : 2*z.2+lane96_586.g.p≤(k:ℤ) := by simp [lane96_586];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 8 9 11) :
    Win n k (add45 z (-2,1)) (add45 z (2,1)) z := by
  have h : lane96_558∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_558 := by simp [room96,lane96_558];omega
  have A : 2*z.2+lane96_558.g.p≤(k:ℤ) := by simp [lane96_558];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-2,3)) (add45 z (2,3)) z := by
  have h : lane96_556∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_556 := by simp [room96,lane96_556];omega
  have A : 2*z.2+lane96_556.g.p≤(k:ℤ) := by simp [lane96_556];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (-1,2)) (add45 z (3,2)) z := by
  have h : lane96_124∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_124 := by simp [room96,lane96_124];omega
  have A : 2*z.2+lane96_124.g.p≤(k:ℤ) := by simp [lane96_124];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (1,2)) z := by
  have h : lane96_452∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_452 := by simp [room96,lane96_452];omega
  have A : 2*z.2+lane96_452.g.p≤(k:ℤ) := by simp [lane96_452];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (3,2)) z := by
  have h : lane96_84∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_84 := by simp [room96,lane96_84];omega
  have A : 2*z.2+lane96_84.g.p≤(k:ℤ) := by simp [lane96_84];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (4,2)) z := by
  have h : lane96_518∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_518 := by simp [room96,lane96_518];omega
  have A : 2*z.2+lane96_518.g.p≤(k:ℤ) := by simp [lane96_518];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_22_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (2,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(2,2))
      (u:=(-2,2)) (v:=(2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,2) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_22_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,2)=(-2,2) := by decide
      have q : add45 (1,0) (1,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_22_4 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,2)=(-2,2) := by decide
      have q : add45 (-1,0) (3,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_22_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,1)=(-2,2) := by decide
      have q : add45 (0,1) (2,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_22_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,3)=(-2,2) := by decide
      have q : add45 (0,-1) (2,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_22_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-3,3)=(-2,2) := by decide
      have q : add45 (1,-1) (1,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_2_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (1,2)) z :=
  flankNode106_22_5 fit

#print axioms northHub106_2_2_1
theorem northHub106_2_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (2,2)) z :=
  flankNode106_22_8 fit

#print axioms northHub106_2_2_2
theorem northHub106_2_2_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (3,2)) z :=
  flankNode106_22_6 fit

#print axioms northHub106_2_2_3
theorem northHub106_2_2_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-1,3)) (add45 z (4,2)) z :=
  flankNode106_22_7 fit

#print axioms northHub106_2_2_4
end OMA.S_oeis_a225551.SolUpper106
