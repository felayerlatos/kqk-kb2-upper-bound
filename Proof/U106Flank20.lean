import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_20_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-5,2)) (add45 z (1,2)) z := by
  have h : lane96_562∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_562 := by simp [room96,lane96_562];omega
  have A : 2*z.2+lane96_562.g.p≤(k:ℤ) := by simp [lane96_562];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (-5,3)) (add45 z (1,3)) z := by
  have h : lane96_816∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_816 := by simp [room96,lane96_816];omega
  have A : 2*z.2+lane96_816.g.p≤(k:ℤ) := by simp [lane96_816];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 8 9 11) :
    Win n k (add45 z (-4,1)) (add45 z (2,1)) z := by
  have h : lane96_604∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_604 := by simp [room96,lane96_604];omega
  have A : 2*z.2+lane96_604.g.p≤(k:ℤ) := by simp [lane96_604];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-4,3)) (add45 z (2,3)) z := by
  have h : lane96_574∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_574 := by simp [room96,lane96_574];omega
  have A : 2*z.2+lane96_574.g.p≤(k:ℤ) := by simp [lane96_574];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 7 10 11) :
    Win n k (add45 z (-3,1)) (add45 z (3,1)) z := by
  have h : lane96_534∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_534 := by simp [room96,lane96_534];omega
  have A : 2*z.2+lane96_534.g.p≤(k:ℤ) := by simp [lane96_534];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 9 8 11) :
    Win n k (add45 z (-3,1)) (add45 z (3,1)) z := by
  have h : lane96_534∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_534 := by simp [room96,lane96_534];omega
  have A : 2*z.2+lane96_534.g.p≤(k:ℤ) := by simp [lane96_534];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (-3,2)) (add45 z (3,2)) z := by
  have h : lane96_528∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_528 := by simp [room96,lane96_528];omega
  have A : 2*z.2+lane96_528.g.p≤(k:ℤ) := by simp [lane96_528];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (-3,2)) (add45 z (3,2)) z := by
  have h : lane96_528∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_528 := by simp [room96,lane96_528];omega
  have A : 2*z.2+lane96_528.g.p≤(k:ℤ) := by simp [lane96_528];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (1,2)) z := by
  have h : lane96_112∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_112 := by simp [room96,lane96_112];omega
  have A : 2*z.2+lane96_112.g.p≤(k:ℤ) := by simp [lane96_112];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (3,2)) z := by
  have h : lane96_264∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_264 := by simp [room96,lane96_264];omega
  have A : 2*z.2+lane96_264.g.p≤(k:ℤ) := by simp [lane96_264];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 8 9 11) :
    Win n k (add45 z (-2,1)) (add45 z (4,1)) z := by
  have h : lane96_526∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_526 := by simp [room96,lane96_526];omega
  have A : 2*z.2+lane96_526.g.p≤(k:ℤ) := by simp [lane96_526];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (-2,3)) (add45 z (4,3)) z := by
  have h : lane96_524∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_524 := by simp [room96,lane96_524];omega
  have A : 2*z.2+lane96_524.g.p≤(k:ℤ) := by simp [lane96_524];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (-1,2)) (add45 z (5,2)) z := by
  have h : lane96_522∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_522 := by simp [room96,lane96_522];omega
  have A : 2*z.2+lane96_522.g.p≤(k:ℤ) := by simp [lane96_522];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 9 12 15) :
    Win n k (add45 z (-1,3)) (add45 z (5,3)) z := by
  have h : lane96_520∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_520 := by simp [room96,lane96_520];omega
  have A : 2*z.2+lane96_520.g.p≤(k:ℤ) := by simp [lane96_520];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_20_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (2,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,3)) (q:=(2,2))
      (u:=(-4,2)) (v:=(2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-4,2) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-5,2)=(-4,2) := by decide
      have q : add45 (1,0) (1,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_6 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-3,2)=(-4,2) := by decide
      have q : add45 (-1,0) (3,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-4,1)=(-4,2) := by decide
      have q : add45 (0,1) (2,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-4,3)=(-4,2) := by decide
      have q : add45 (0,-1) (2,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-5,3)=(-4,2) := by decide
      have q : add45 (1,-1) (1,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_4 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-3,1)=(-4,2) := by decide
      have q : add45 (-1,1) (3,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_20_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (4,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-3,3)) (q:=(4,2))
      (u:=(-2,2)) (v:=(4,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,2) (4,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_7 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-3,2)=(-2,2) := by decide
      have q : add45 (1,0) (3,2)=(4,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_12 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,2)=(-2,2) := by decide
      have q : add45 (-1,0) (5,2)=(4,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_10 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,1)=(-2,2) := by decide
      have q : add45 (0,1) (4,1)=(4,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_11 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (-2,3)=(-2,2) := by decide
      have q : add45 (0,-1) (4,3)=(4,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_5 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,1)=(-2,2) := by decide
      have q : add45 (1,1) (3,1)=(4,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_20_13 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,3)=(-2,2) := by decide
      have q : add45 (-1,-1) (5,3)=(4,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_2_0_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (1,2)) z :=
  flankNode106_20_8 fit

#print axioms northHub106_2_0_1
theorem northHub106_2_0_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (2,2)) z :=
  flankNode106_20_14 fit

#print axioms northHub106_2_0_2
theorem northHub106_2_0_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (3,2)) z :=
  flankNode106_20_9 fit

#print axioms northHub106_2_0_3
theorem northHub106_2_0_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (-3,3)) (add45 z (4,2)) z :=
  flankNode106_20_15 fit

#print axioms northHub106_2_0_4
end OMA.S_oeis_a225551.SolUpper106
