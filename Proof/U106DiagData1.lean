import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem flankNode106_DiagData1_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 17 24) :
    Win n k (add45 z (-1,3)) (add45 z (-4,5)) z := by
  have h : lane104_970∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_970 := by simp [room96,lane104_970];omega
  have A : 2*z.2+lane104_970.g.p≤(k:ℤ) := by simp [lane104_970];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 16 22) :
    Win n k (add45 z (-1,3)) (add45 z (-3,1)) z := by
  have h : lane96_74∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_74 := by simp [room96,lane96_74];omega
  have A : 2*z.2+lane96_74.g.p≤(k:ℤ) := by simp [lane96_74];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 17 24) :
    Win n k (add45 z (-1,3)) (add45 z (-3,1)) z := by
  have h : lane96_74∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_74 := by simp [room96,lane96_74];omega
  have A : 2*z.2+lane96_74.g.p≤(k:ℤ) := by simp [lane96_74];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 17 24) :
    Win n k (add45 z (-1,4)) (add45 z (-3,2)) z := by
  have h : lane96_42∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_42 := by simp [room96,lane96_42];omega
  have A : 2*z.2+lane96_42.g.p≤(k:ℤ) := by simp [lane96_42];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 6 18 26) :
    Win n k (add45 z (-1,4)) (add45 z (-3,2)) z := by
  have h : lane96_42∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_42 := by simp [room96,lane96_42];omega
  have A : 2*z.2+lane96_42.g.p≤(k:ℤ) := by simp [lane96_42];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 20) :
    Win n k (add45 z (0,2)) (add45 z (-2,-3)) z := by
  have h : lane96_73∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_73 := by simp [room96,lane96_73];omega
  have A : 2*z.2+lane96_73.g.p≤(k:ℤ) := by simp [lane96_73];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 22) :
    Win n k (add45 z (0,2)) (add45 z (-2,1)) z := by
  have h : lane104_69∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_69 := by simp [room96,lane104_69];omega
  have A : 2*z.2+lane104_69.g.p≤(k:ℤ) := by simp [lane104_69];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 17 24) :
    Win n k (add45 z (0,3)) (add45 z (-4,5)) z := by
  have h : lane96_579∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_579 := by simp [room96,lane96_579];omega
  have A : 2*z.2+lane96_579.g.p≤(k:ℤ) := by simp [lane96_579];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 18 24) :
    Win n k (add45 z (0,3)) (add45 z (-3,5)) z := by
  have h : lane104_973∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_973 := by simp [room96,lane104_973];omega
  have A : 2*z.2+lane104_973.g.p≤(k:ℤ) := by simp [lane104_973];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 22) :
    Win n k (add45 z (0,3)) (add45 z (-2,1)) z := by
  have h : lane96_15∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_15 := by simp [room96,lane96_15];omega
  have A : 2*z.2+lane96_15.g.p≤(k:ℤ) := by simp [lane96_15];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 18 24) :
    Win n k (add45 z (0,4)) (add45 z (-2,-1)) z := by
  have h : lane96_351∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_351 := by simp [room96,lane96_351];omega
  have A : 2*z.2+lane96_351.g.p≤(k:ℤ) := by simp [lane96_351];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 5 19 26) :
    Win n k (add45 z (0,4)) (add45 z (-2,3)) z := by
  have h : lane96_93∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_93 := by simp [room96,lane96_93];omega
  have A : 2*z.2+lane96_93.g.p≤(k:ℤ) := by simp [lane96_93];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 22) :
    Win n k (add45 z (1,2)) (add45 z (-4,3)) z := by
  have h : lane96_551∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_551 := by simp [room96,lane96_551];omega
  have A : 2*z.2+lane96_551.g.p≤(k:ℤ) := by simp [lane96_551];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 15 18) :
    Win n k (add45 z (1,2)) (add45 z (-2,3)) z := by
  have h : lane104_517∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_517 := by simp [room96,lane104_517];omega
  have A : 2*z.2+lane104_517.g.p≤(k:ℤ) := by simp [lane104_517];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 22) :
    Win n k (add45 z (1,2)) (add45 z (-2,4)) z := by
  have h : lane104_977∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_977 := by simp [room96,lane104_977];omega
  have A : 2*z.2+lane104_977.g.p≤(k:ℤ) := by simp [lane104_977];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 20) :
    Win n k (add45 z (1,2)) (add45 z (-1,-3)) z := by
  have h : lane96_299∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_299 := by simp [room96,lane96_299];omega
  have A : 2*z.2+lane96_299.g.p≤(k:ℤ) := by simp [lane96_299];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 18 24) :
    Win n k (add45 z (1,3)) (add45 z (-3,5)) z := by
  have h : lane96_581∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_581 := by simp [room96,lane96_581];omega
  have A : 2*z.2+lane96_581.g.p≤(k:ℤ) := by simp [lane96_581];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 19 24) :
    Win n k (add45 z (1,3)) (add45 z (-2,5)) z := by
  have h : lane104_975∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_975 := by simp [room96,lane104_975];omega
  have A : 2*z.2+lane104_975.g.p≤(k:ℤ) := by simp [lane104_975];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 19 24) :
    Win n k (add45 z (1,4)) (add45 z (-1,2)) z := by
  have h : lane96_449∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_449 := by simp [room96,lane96_449];omega
  have A : 2*z.2+lane96_449.g.p≤(k:ℤ) := by simp [lane96_449];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 20 26) :
    Win n k (add45 z (1,4)) (add45 z (-1,2)) z := by
  have h : lane96_449∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_449 := by simp [room96,lane96_449];omega
  have A : 2*z.2+lane96_449.g.p≤(k:ℤ) := by simp [lane96_449];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 5 4 20 26) :
    Win n k (add45 z (1,4)) (add45 z (-1,3)) z := by
  have h : lane96_223∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_223 := by simp [room96,lane96_223];omega
  have A : 2*z.2+lane96_223.g.p≤(k:ℤ) := by simp [lane96_223];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 20) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have h : lane96_537∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have A : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 15 18) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 20) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 18) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have h : lane104_529∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_529 := by simp [room96,lane104_529];omega
  have A : 2*z.2+lane104_529.g.p≤(k:ℤ) := by simp [lane104_529];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 20) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 22) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 18) :
    Win n k (add45 z (2,2)) (add45 z (-1,3)) z := by
  have h : lane104_519∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_519 := by simp [room96,lane104_519];omega
  have A : 2*z.2+lane104_519.g.p≤(k:ℤ) := by simp [lane104_519];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 19 24) :
    Win n k (add45 z (2,3)) (add45 z (-3,4)) z := by
  have h : lane96_577∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_577 := by simp [room96,lane96_577];omega
  have A : 2*z.2+lane96_577.g.p≤(k:ℤ) := by simp [lane96_577];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 22) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have h : lane96_583∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have A : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 19 24) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have h : lane96_583∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have A : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 17 18) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have h : lane96_539∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have A : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 18) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have h : lane96_603∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have A : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 19 22) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have h : lane96_561∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have A : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 2 20 24) :
    Win n k (add45 z (3,3)) (add45 z (-2,4)) z := by
  have h : lane96_591∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_591 := by simp [room96,lane96_591];omega
  have A : 2*z.2+lane96_591.g.p≤(k:ℤ) := by simp [lane96_591];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 22) :
    Win n k (add45 z (3,3)) (add45 z (-1,5)) z := by
  have h : lane96_601∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_601 := by simp [room96,lane96_601];omega
  have A : 2*z.2+lane96_601.g.p≤(k:ℤ) := by simp [lane96_601];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 21) :
    Win n k (add45 z (0,2)) (add45 z (-2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(-2,4))
      (u:=(0,2)) (v:=(-2,0)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (-2,0)=[(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_9 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (-2,1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_1 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (-3,1)=(-2,0) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 23) :
    Win n k (add45 z (0,2)) (add45 z (-2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(-2,5))
      (u:=(0,2)) (v:=(-3,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,2) (-3,4)=[(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_14 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,2)=(0,2) := by decide
      have q : add45 (-1,0) (-2,4)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_8 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (0,3)=(0,2) := by decide
      have q : add45 (0,-1) (-3,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_0 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,3)=(0,2) := by decide
      have q : add45 (1,-1) (-4,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_17 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,3)=(0,2) := by decide
      have q : add45 (-1,-1) (-2,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 15 23) :
    Win n k (add45 z (0,3)) (add45 z (-4,5)) z := by
  have h : lane96_579∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_579 := by simp [room96,lane96_579];omega
  have A : 2*z.2+lane96_579.g.p≤(k:ℤ) := by simp [lane96_579];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 23) :
    Win n k (add45 z (0,3)) (add45 z (-2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(-2,5))
      (u:=(0,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_1 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_3 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,4)=(0,3) := by decide
      have q : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_18 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,4)=(0,3) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 18 25) :
    Win n k (add45 z (0,3)) (add45 z (-2,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(-2,6))
      (u:=(0,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_2 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,3)=(0,3) := by decide
      have q : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_4 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (-1,4)=(0,3) := by decide
      have q : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_19 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (1,4)=(0,3) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 21) :
    Win n k (add45 z (1,2)) (add45 z (-2,4)) z := by
  have h : lane104_977∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_977 := by simp [room96,lane104_977];omega
  have A : 2*z.2+lane104_977.g.p≤(k:ℤ) := by simp [lane104_977];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 23) :
    Win n k (add45 z (1,2)) (add45 z (-2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(-2,5))
      (u:=(1,2)) (v:=(-3,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-3,4)=[(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_26 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (-2,4)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_16 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-3,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_7 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-4,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_23 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,1)=(1,2) := by decide
      have q : add45 (-1,1) (-2,3)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_30 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,3)=(1,2) := by decide
      have q : add45 (-1,-1) (-2,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 16 23) :
    Win n k (add45 z (1,3)) (add45 z (-3,5)) z := by
  have h : lane96_581∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_581 := by simp [room96,lane96_581];omega
  have A : 2*z.2+lane96_581.g.p≤(k:ℤ) := by simp [lane96_581];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 23) :
    Win n k (add45 z (1,3)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(-1,5))
      (u:=(1,3)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_15 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (1,2)=(1,3) := by decide
      have q : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_5 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,2)=(1,3) := by decide
      have q : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_10 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,4)=(1,3) := by decide
      have q : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 19 25) :
    Win n k (add45 z (1,3)) (add45 z (-1,6)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(-1,6))
      (u:=(1,3)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,3) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_20 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,4)=(1,3) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_6 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (0,2)=(1,3) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_11 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,4)=(1,3) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 15 17) :
    Win n k (add45 z (2,-1)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-1,2))
      (u:=(2,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-1,2)=[(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_24 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 15 17) :
    Win n k (add45 z (2,0)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-1,2))
      (u:=(2,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_27 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_13 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 19) :
    Win n k (add45 z (2,0)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-1,3))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_31 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,0)=(2,0) := by decide
      have q : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_21 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 15 19) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have h : lane96_589∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have A : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 21) :
    Win n k (add45 z (2,1)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-1,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_25 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,2)=(3,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_32 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,1)=(3,2) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_35 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_22 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,1)=(3,2) := by decide
      have q : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_29 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,3)=(3,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 21) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 21) :
    Win n k (add45 z (2,2)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(-1,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_25 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,2)=(3,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_32 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,1)=(3,2) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_35 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,3)=(3,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_22 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (2,1)=(3,2) := by decide
      have q : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_29 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,3)=(3,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 23) :
    Win n k (add45 z (2,2)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(-1,5))
      (u:=(2,2)) (v:=(-3,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,2) (-3,3)=[(1,0),(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_12 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (1,2)=(2,2) := by decide
      have q : add45 (1,0) (-4,3)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_33 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,2)=(2,2) := by decide
      have q : add45 (-1,0) (-2,3)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_21 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,1)=(2,2) := by decide
      have q : add45 (0,1) (-3,2)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_28 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,3)=(2,2) := by decide
      have q : add45 (0,-1) (-3,4)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_34 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,3)=(2,2) := by decide
      have q : add45 (-1,-1) (-2,4)=(-3,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 23) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have h : lane96_583∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have A : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 15 17) :
    Win n k (add45 z (3,0)) (add45 z (-1,2)) z := by
  have h : lane96_541∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_541 := by simp [room96,lane96_541];omega
  have A : 2*z.2+lane96_541.g.p≤(k:ℤ) := by simp [lane96_541];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 15 22) :
    Win n k (add45 z (0,2)) (add45 z (-3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(-3,4))
      (u:=(1,2)) (v:=(-3,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-3,4)=[(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_51 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (-2,4)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_43 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-3,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_38 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-4,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_49 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,1)=(1,2) := by decide
      have q : add45 (-1,1) (-2,3)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_54 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,3)=(1,2) := by decide
      have q : add45 (-1,-1) (-2,5)=(-3,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 16 24) :
    Win n k (add45 z (0,3)) (add45 z (-3,5)) z := by
  have h : lane104_973∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_973 := by simp [room96,lane104_973];omega
  have A : 2*z.2+lane104_973.g.p≤(k:ℤ) := by simp [lane104_973];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 (-1) 13 16) :
    Win n k (add45 z (1,-2)) (add45 z (-2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(-2,1))
      (u:=(2,-1)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,-1) (-2,1)=[(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_55 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,0)=(2,-1) := by decide
      have q : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 15 22) :
    Win n k (add45 z (1,2)) (add45 z (-3,4)) z := by
  have h : lane104_287∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_287 := by simp [room96,lane104_287];omega
  have A : 2*z.2+lane104_287.g.p≤(k:ℤ) := by simp [lane104_287];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 17 24) :
    Win n k (add45 z (1,3)) (add45 z (-2,5)) z := by
  have h : lane104_975∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_975 := by simp [room96,lane104_975];omega
  have A : 2*z.2+lane104_975.g.p≤(k:ℤ) := by simp [lane104_975];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 20) :
    Win n k (add45 z (2,-1)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-1,3))
      (u:=(2,0)) (v:=(-1,3)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-1,3)=[(0,1),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_46 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,-1)=(2,0) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_50 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_62 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 20) :
    Win n k (add45 z (2,0)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-1,3))
      (u:=(2,1)) (v:=(-1,3)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-1,3)=[(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_47 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_52 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_41 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_63 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 20) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have h : lane104_529∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_529 := by simp [room96,lane104_529];omega
  have A : 2*z.2+lane104_529.g.p≤(k:ℤ) := by simp [lane104_529];omega
  exact topWin104 N h (by omega) M A K

private theorem flankNode106_DiagData1_64 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 24) :
    Win n k (add45 z (2,1)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-1,5))
      (u:=(1,2)) (v:=(-1,5)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-1,5)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_37 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-2,5)=(-1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_45 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-1,6)=(-1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_40 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-2,6)=(-1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_65 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 22) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have h : lane96_585∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have A : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_66 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 22) :
    Win n k (add45 z (2,2)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(-1,4))
      (u:=(1,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-1,4)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_36 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_44 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_39 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_67 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 18 24) :
    Win n k (add45 z (2,3)) (add45 z (-1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(-1,5))
      (u:=(1,2)) (v:=(-1,5)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-1,5)=[(1,0),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_37 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-2,5)=(-1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_45 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-1,6)=(-1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_40 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-2,6)=(-1,5) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_68 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 15 18) :
    Win n k (add45 z (3,0)) (add45 z (-1,2)) z := by
  have h : lane96_541∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_541 := by simp [room96,lane96_541];omega
  have A : 2*z.2+lane96_541.g.p≤(k:ℤ) := by simp [lane96_541];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_69 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 20) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have h : lane96_603∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have A : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 N h (by omega) M A K

private theorem flankNode106_DiagData1_70 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 22) :
    Win n k (add45 z (3,2)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(-1,4))
      (u:=(2,1)) (v:=(-1,4)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-1,4)=[(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_48 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,0)=(2,1) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_53 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_42 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_71 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 15 21) :
    Win n k (add45 z (2,0)) (add45 z (-2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-2,3))
      (u:=(2,1)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,1) (-2,3)=[(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_69 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (3,1)=(2,1) := by decide
      have q : add45 (-1,0) (-1,3)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_65 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,2)=(2,1) := by decide
      have q : add45 (0,-1) (-2,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_59 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (1,2)=(2,1) := by decide
      have q : add45 (1,-1) (-3,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_68 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (3,0)=(2,1) := by decide
      have q : add45 (-1,1) (-1,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_70 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (3,2)=(2,1) := by decide
      have q : add45 (-1,-1) (-1,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_72 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 16 23) :
    Win n k (add45 z (2,1)) (add45 z (-2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-2,4))
      (u:=(1,2)) (v:=(-2,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (1,2) (-2,4)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_56 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (0,2)=(1,2) := by decide
      have q : add45 (1,0) (-3,4)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_66 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (2,2)=(1,2) := by decide
      have q : add45 (-1,0) (-1,4)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_60 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (1,3)=(1,2) := by decide
      have q : add45 (0,-1) (-2,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_57 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (0,3)=(1,2) := by decide
      have q : add45 (1,-1) (-3,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_63 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (2,1)=(1,2) := by decide
      have q : add45 (-1,1) (-1,3)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_67 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (2,3)=(1,2) := by decide
      have q : add45 (-1,-1) (-1,5)=(-2,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_73 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 15 19) :
    Win n k (add45 z (3,-1)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(-1,2))
      (u:=(2,-1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,-1) (-1,2)=[(0,-1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_62 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,0)=(2,-1) := by decide
      have q : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_58 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (1,-2)=(2,-1) := by decide
      have q : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_74 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 17 23) :
    Win n k (add45 z (3,1)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(-1,4))
      (u:=(2,0)) (v:=(-1,4)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (2,0) (-1,4)=[(0,1),(0,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_61 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (2,-1)=(2,0) := by decide
      have q : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_64 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (2,1)=(2,0) := by decide
      have q : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem flankNode106_DiagData1_75 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 22) :
    Win n k (add45 z (3,0)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(2,3))
      (u:=(3,0)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (3,0) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_71 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (2,0)=(3,0) := by decide
      have q : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_73 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (3,-1)=(3,0) := by decide
      have q : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_74 (nextBridgeFit102 (f:=(0,-1)) fit)
      have w : add45 (0,-1) (3,1)=(3,0) := by decide
      have q : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := flankNode106_DiagData1_72 (nextBridgeFit102 (f:=(1,-1)) fit)
      have w : add45 (1,-1) (2,1)=(3,0) := by decide
      have q : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem diagHub106_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 16 22) :
    Win n k (add45 z (3,0)) (add45 z (2,3)) z :=
  flankNode106_DiagData1_75 fit

#print axioms diagHub106_1
end OMA.S_oeis_a225551.SolUpper106
