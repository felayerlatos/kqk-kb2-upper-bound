import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_25_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 10 9 13) :
    Win n k (add45 z (0,3)) (add45 z (1,2)) z := by
  have h : lane104_52∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_52 := by simp [room96,lane104_52];omega
  have A : 2*z.2+lane104_52.g.p≤(k:ℤ) := by simp [lane104_52];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 11 10 15) :
    Win n k (add45 z (0,4)) (add45 z (1,3)) z := by
  have h : lane104_1046∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1046 := by simp [room96,lane104_1046];omega
  have A : 2*z.2+lane104_1046.g.p≤(k:ℤ) := by simp [lane104_1046];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 8 9 11) :
    Win n k (add45 z (1,2)) (add45 z (2,1)) z := by
  have h : lane104_1067∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1067 := by simp [room96,lane104_1067];omega
  have A : 2*z.2+lane104_1067.g.p≤(k:ℤ) := by simp [lane104_1067];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (1,4)) (add45 z (1,3)) z := by
  have h : lane96_19∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_19 := by simp [room96,lane96_19];omega
  have A : 2*z.2+lane96_19.g.p≤(k:ℤ) := by simp [lane96_19];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_25_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 10 11 15) :
    Win n k (add45 z (1,4)) (add45 z (2,3)) z := by
  have h : lane104_1049∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1049 := by simp [room96,lane104_1049];omega
  have A : 2*z.2+lane104_1049.g.p≤(k:ℤ) := by simp [lane104_1049];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 7 10 11) :
    Win n k (add45 z (2,2)) (add45 z (2,1)) z := by
  have h : lane104_979∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_979 := by simp [room96,lane104_979];omega
  have A : 2*z.2+lane104_979.g.p≤(k:ℤ) := by simp [lane104_979];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 7 10 11) :
    Win n k (add45 z (2,2)) (add45 z (3,1)) z := by
  have h : lane104_1029∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1029 := by simp [room96,lane104_1029];omega
  have A : 2*z.2+lane104_1029.g.p≤(k:ℤ) := by simp [lane104_1029];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 8 11 13) :
    Win n k (add45 z (2,3)) (add45 z (3,2)) z := by
  have h : lane104_1027∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1027 := by simp [room96,lane104_1027];omega
  have A : 2*z.2+lane104_1027.g.p≤(k:ℤ) := by simp [lane104_1027];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (3,2)) z := by
  have h : lane104_1027∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1027 := by simp [room96,lane104_1027];omega
  have A : 2*z.2+lane104_1027.g.p≤(k:ℤ) := by simp [lane104_1027];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (4,2)) z := by
  have h : lane96_181∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_181 := by simp [room96,lane96_181];omega
  have A : 2*z.2+lane96_181.g.p≤(k:ℤ) := by simp [lane96_181];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_25_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 9 12 15) :
    Win n k (add45 z (2,4)) (add45 z (2,3)) z := by
  have h : lane104_95∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_95 := by simp [room96,lane104_95];omega
  have A : 2*z.2+lane104_95.g.p≤(k:ℤ) := by simp [lane104_95];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_25_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(1,2))
      (u:=(1,3)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_5 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,2)=(1,3) := by decide
      have q : add45 (-1,1) (2,1)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_10 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,4)=(1,3) := by decide
      have q : add45 (-1,-1) (2,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_25_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (2,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(2,2))
      (u:=(1,3)) (v:=(2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,3)=(1,3) := by decide
      have q : add45 (1,0) (1,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_7 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,3)=(1,3) := by decide
      have q : add45 (-1,0) (3,2)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_2 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,2)=(1,3) := by decide
      have q : add45 (0,1) (2,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_4 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (2,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,4)=(1,3) := by decide
      have q : add45 (1,-1) (1,3)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_25_6 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,2)=(1,3) := by decide
      have q : add45 (-1,1) (3,1)=(2,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem northHub106_2_5_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (1,2)) z :=
  flankNode106_25_11 fit

#print axioms northHub106_2_5_1
theorem northHub106_2_5_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (2,2)) z :=
  flankNode106_25_12 fit

#print axioms northHub106_2_5_2
theorem northHub106_2_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (3,2)) z :=
  flankNode106_25_8 fit

#print axioms northHub106_2_5_3
theorem northHub106_2_5_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 9 10 14) :
    Win n k (add45 z (2,3)) (add45 z (4,2)) z :=
  flankNode106_25_9 fit

#print axioms northHub106_2_5_4
end OMA.S_oeis_a225551.SolUpper106
