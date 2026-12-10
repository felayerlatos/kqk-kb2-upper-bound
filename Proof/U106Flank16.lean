import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_16_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z := by
  have h : lane104_1067∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1067 := by simp [room96,lane104_1067];omega
  have A : 2*z.2+lane104_1067.g.p≤(k:ℤ) := by simp [lane104_1067];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (1,4)) (add45 z (1,2)) z := by
  have h : lane104_33∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_33 := by simp [room96,lane104_33];omega
  have A : 2*z.2+lane104_33.g.p≤(k:ℤ) := by simp [lane104_33];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have h : lane96_255∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have A : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_16_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (2,3)) (add45 z (3,2)) z := by
  have h : lane104_1027∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1027 := by simp [room96,lane104_1027];omega
  have A : 2*z.2+lane104_1027.g.p≤(k:ℤ) := by simp [lane104_1027];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (3,1)) (add45 z (2,1)) z := by
  have h : lane96_257∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_257 := by simp [room96,lane96_257];omega
  have A : 2*z.2+lane96_257.g.p≤(k:ℤ) := by simp [lane96_257];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_16_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (3,2)) (add45 z (4,1)) z := by
  have h : lane104_1073∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1073 := by simp [room96,lane104_1073];omega
  have A : 2*z.2+lane104_1073.g.p≤(k:ℤ) := by simp [lane104_1073];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (4,1)) z := by
  have h : lane104_1073∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1073 := by simp [room96,lane104_1073];omega
  have A : 2*z.2+lane104_1073.g.p≤(k:ℤ) := by simp [lane104_1073];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (3,3)) (add45 z (3,1)) z := by
  have h : lane104_1083∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1083 := by simp [room96,lane104_1083];omega
  have A : 2*z.2+lane104_1083.g.p≤(k:ℤ) := by simp [lane104_1083];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 9 12 15) :
    Win n k (add45 z (3,3)) (add45 z (4,2)) z := by
  have h : lane104_1071∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1071 := by simp [room96,lane104_1071];omega
  have A : 2*z.2+lane104_1071.g.p≤(k:ℤ) := by simp [lane104_1071];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 9 12 15) :
    Win n k (add45 z (3,4)) (add45 z (3,2)) z := by
  have h : lane104_1065∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1065 := by simp [room96,lane104_1065];omega
  have A : 2*z.2+lane104_1065.g.p≤(k:ℤ) := by simp [lane104_1065];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_16_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (1,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(1,1))
      (u:=(2,1)) (v:=(1,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (1,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_4 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,1)=(2,1) := by decide
      have q : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_2 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_16_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(2,1))
      (u:=(2,3)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,3) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_7 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,3)=(2,3) := by decide
      have q : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,4)=(2,3) := by decide
      have q : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_9 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,4)=(2,3) := by decide
      have q : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_16_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(3,1))
      (u:=(2,2)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,2) (3,1)=[(1,0),(-1,0),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,2)=(2,2) := by decide
      have q : add45 (1,0) (2,1)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_5 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,2)=(2,2) := by decide
      have q : add45 (-1,0) (4,1)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,3)=(2,2) := by decide
      have q : add45 (0,-1) (3,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_16_8 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,3)=(2,2) := by decide
      have q : add45 (-1,-1) (4,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_1_6_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (1,1)) z :=
  flankNode106_16_10 fit

#print axioms northHub106_1_6_1
theorem northHub106_1_6_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (2,1)) z :=
  flankNode106_16_11 fit

#print axioms northHub106_1_6_2
theorem northHub106_1_6_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (3,1)) z :=
  flankNode106_16_12 fit

#print axioms northHub106_1_6_3
theorem northHub106_1_6_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (3,2)) (add45 z (4,1)) z :=
  flankNode106_16_6 fit

#print axioms northHub106_1_6_4
end OMA.S_oeis_a225551.SolUpper106
