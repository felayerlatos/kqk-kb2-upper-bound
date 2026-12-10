import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem lipNode107_5_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (-3,5)) (add45 z (1,-2)) z := by
  have h : lane104_708∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_708 := by simp [room96,lane104_708];omega
  have A : 2*z.2+lane104_708.g.p≤(k:ℤ) := by simp [lane104_708];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-2,4)) (add45 z (-5,-2)) z := by
  have h : lane96_438∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_438 := by simp [room96,lane96_438];omega
  have A : 2*z.2+lane96_438.g.p≤(k:ℤ) := by simp [lane96_438];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 14 10 30) :
    Win n k (add45 z (-2,4)) (add45 z (-1,-3)) z := by
  have h : lane104_934∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_934 := by simp [room96,lane104_934];omega
  have A : 2*z.2+lane104_934.g.p≤(k:ℤ) := by simp [lane104_934];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 16 12 34) :
    Win n k (add45 z (-2,5)) (add45 z (-5,-1)) z := by
  have h : lane96_416∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_416 := by simp [room96,lane96_416];omega
  have A : 2*z.2+lane96_416.g.p≤(k:ℤ) := by simp [lane96_416];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 15 11 32) :
    Win n k (add45 z (-2,5)) (add45 z (-1,-2)) z := by
  have h : lane104_932∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_932 := by simp [room96,lane104_932];omega
  have A : 2*z.2+lane104_932.g.p≤(k:ℤ) := by simp [lane104_932];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-2,5)) (add45 z (1,-2)) z := by
  have h : lane96_728∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_728 := by simp [room96,lane96_728];omega
  have A : 2*z.2+lane96_728.g.p≤(k:ℤ) := by simp [lane96_728];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 32) :
    Win n k (add45 z (-1,4)) (add45 z (-4,-2)) z := by
  have h : lane96_382∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_382 := by simp [room96,lane96_382];omega
  have A : 2*z.2+lane96_382.g.p≤(k:ℤ) := by simp [lane96_382];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 12 16 34) :
    Win n k (add45 z (-1,5)) (add45 z (3,-2)) z := by
  have h : lane104_532∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_532 := by simp [room96,lane104_532];omega
  have A : 2*z.2+lane104_532.g.p≤(k:ℤ) := by simp [lane104_532];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 13 17 36) :
    Win n k (add45 z (-1,6)) (add45 z (3,-1)) z := by
  have h : lane104_464∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_464 := by simp [room96,lane104_464];omega
  have A : 2*z.2+lane104_464.g.p≤(k:ℤ) := by simp [lane104_464];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (0,4)) (add45 z (-3,-2)) z := by
  have h : lane96_319∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_319 := by simp [room96,lane96_319];omega
  have A : 2*z.2+lane96_319.g.p≤(k:ℤ) := by simp [lane96_319];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 12 12 12 30) :
    Win n k (add45 z (0,4)) (add45 z (1,-3)) z := by
  have h : lane104_930∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_930 := by simp [room96,lane104_930];omega
  have A : 2*z.2+lane104_930.g.p≤(k:ℤ) := by simp [lane104_930];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 34) :
    Win n k (add45 z (0,5)) (add45 z (-3,-1)) z := by
  have h : lane96_167∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_167 := by simp [room96,lane96_167];omega
  have A : 2*z.2+lane96_167.g.p≤(k:ℤ) := by simp [lane96_167];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 32) :
    Win n k (add45 z (0,5)) (add45 z (1,-2)) z := by
  have h : lane104_14∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_14 := by simp [room96,lane104_14];omega
  have A : 2*z.2+lane104_14.g.p≤(k:ℤ) := by simp [lane104_14];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (0,5)) (add45 z (3,-2)) z := by
  have h : lane104_208∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_208 := by simp [room96,lane104_208];omega
  have A : 2*z.2+lane104_208.g.p≤(k:ℤ) := by simp [lane104_208];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (0,6)) (add45 z (3,-1)) z := by
  have h : lane104_22∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_22 := by simp [room96,lane104_22];omega
  have A : 2*z.2+lane104_22.g.p≤(k:ℤ) := by simp [lane104_22];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (-2,5)) (add45 z (1,-3)) z := by
  have h : lane96_690∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_690 := by simp [room96,lane96_690];omega
  have A : 2*z.2+lane96_690.g.p≤(k:ℤ) := by simp [lane96_690];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 14 12 33) :
    Win n k (add45 z (-1,5)) (add45 z (-4,-2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,5)) (q:=(-4,-2))
      (u:=(-1,5)) (v:=(0,-2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,5) (0,-2)=[(1,0),(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_4 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,5)=(-1,5) := by decide
      have q : add45 (1,0) (-1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_12 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,5)=(-1,5) := by decide
      have q : add45 (-1,0) (1,-2)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_2 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,4)=(-1,5) := by decide
      have q : add45 (1,1) (-1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_10 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (1,-3)=(0,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_5_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 12 14 33) :
    Win n k (add45 z (-1,5)) (add45 z (2,-3)) z := by
  have h : lane96_650∈topBook96.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane96_650 := by simp [room96,lane96_650];omega
  have A : 2*z.2+lane96_650.g.p≤(k:ℤ) := by simp [lane96_650];omega
  exact topWin96 N h (by omega) M A K

private theorem lipNode107_5_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 15 13 35) :
    Win n k (add45 z (-1,6)) (add45 z (-4,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(-4,-1))
      (u:=(-1,5)) (v:=(-4,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,5) (-4,-1)=[(1,0),(-1,0),(0,1),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_3 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-2,5)=(-1,5) := by decide
      have q : add45 (1,0) (-5,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_11 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,5)=(-1,5) := by decide
      have q : add45 (-1,0) (-3,-1)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_6 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-1,4)=(-1,5) := by decide
      have q : add45 (0,1) (-4,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_1 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,4)=(-1,5) := by decide
      have q : add45 (1,1) (-5,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_9 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,4)=(-1,5) := by decide
      have q : add45 (-1,1) (-3,-2)=(-4,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_5_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,6)) (add45 z (1,5)) z := by
  have h : lane104_652∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_652 := by simp [room96,lane104_652];omega
  have A : 2*z.2+lane104_652.g.p≤(k:ℤ) := by simp [lane104_652];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,6)) (add45 z (2,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,6)) (q:=(2,5))
      (u:=(-1,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-1,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_14 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (0,6)=(-1,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_5 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-2,5)=(-1,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_13 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (0,5)=(-1,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_5_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 14 16 37) :
    Win n k (add45 z (-1,7)) (add45 z (2,-1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-1,7)) (q:=(2,-1))
      (u:=(-2,6)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (2,-1)=[(-1,0),(1,1),(-1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_8 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (-1,6)=(-2,6) := by decide
      have q : add45 (-1,0) (3,-1)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_0 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-3,5)=(-2,6) := by decide
      have q : add45 (1,1) (1,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_7 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (3,-2)=(2,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_5_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 11 13 13 33) :
    Win n k (add45 z (0,5)) (add45 z (-3,-2)) z := by
  have h : lane104_209∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_209 := by simp [room96,lane104_209];omega
  have A : 2*z.2+lane104_209.g.p≤(k:ℤ) := by simp [lane104_209];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,6)) (add45 z (1,5)) z := by
  have h : lane104_42∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_42 := by simp [room96,lane104_42];omega
  have A : 2*z.2+lane104_42.g.p≤(k:ℤ) := by simp [lane104_42];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,6)) (add45 z (2,5)) z := by
  have h : lane104_462∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_462 := by simp [room96,lane104_462];omega
  have A : 2*z.2+lane104_462.g.p≤(k:ℤ) := by simp [lane104_462];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 13 15 35) :
    Win n k (add45 z (1,6)) (add45 z (-2,-1)) z := by
  have h : lane104_733∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_733 := by simp [room96,lane104_733];omega
  have A : 2*z.2+lane104_733.g.p≤(k:ℤ) := by simp [lane104_733];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,6)) (add45 z (2,5)) z := by
  have h : lane104_13∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_13 := by simp [room96,lane104_13];omega
  have A : 2*z.2+lane104_13.g.p≤(k:ℤ) := by simp [lane104_13];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,6)) (add45 z (3,5)) z := by
  have h : lane104_191∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_191 := by simp [room96,lane104_191];omega
  have A : 2*z.2+lane104_191.g.p≤(k:ℤ) := by simp [lane104_191];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,6)) (add45 z (3,5)) z := by
  have h : lane104_1051∈topBook104.toList := by decide
  obtain ⟨N,Y,L,R,C,K⟩ := fit
  have M : room96 n z lane104_1051 := by simp [room96,lane104_1051];omega
  have A : 2*z.2+lane104_1051.g.p≤(k:ℤ) := by simp [lane104_1051];omega
  exact topWin104 N h (by omega) M A K

private theorem lipNode107_5_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,6)) (add45 z (1,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(-2,6)) (q:=(1,5))
      (u:=(-2,6)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (-2,6) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_15 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (-2,5)=(-2,6) := by decide
      have q : add45 (0,1) (1,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_17 (nextBridgeFit102 (f:=(-1,1)) fit)
      have w : add45 (-1,1) (-1,5)=(-2,6) := by decide
      have q : add45 (-1,1) (2,-3)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_21 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have w : add45 (-1,-1) (-1,7)=(-2,6) := by decide
      have q : add45 (-1,-1) (2,-1)=(1,-2) := by decide
      simpa only [←shiftAssoc94,w,q] using M

private theorem lipNode107_5_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,6)) (add45 z (3,5)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,6)) (q:=(3,5))
      (u:=(0,6)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f ff
    have R : replies94 (0,6) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_18 (nextBridgeFit102 (f:=(1,0)) fit)
      have w : add45 (1,0) (-1,6)=(0,6) := by decide
      have q : add45 (1,0) (-4,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_25 (nextBridgeFit102 (f:=(-1,0)) fit)
      have w : add45 (-1,0) (1,6)=(0,6) := by decide
      have q : add45 (-1,0) (-2,-1)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_22 (nextBridgeFit102 (f:=(0,1)) fit)
      have w : add45 (0,1) (0,5)=(0,6) := by decide
      have q : add45 (0,1) (-3,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M
    · refine ⟨by decide,?_⟩
      have M := lipNode107_5_16 (nextBridgeFit102 (f:=(1,1)) fit)
      have w : add45 (1,1) (-1,5)=(0,6) := by decide
      have q : add45 (1,1) (-4,-2)=(-3,-1) := by decide
      simpa only [←shiftAssoc94,w,q] using M

theorem lipHub107_5_1_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-2,6)) (add45 z (1,5)) z :=
  lipNode107_5_29 fit

#print axioms lipHub107_5_1_1
theorem lipHub107_5_2_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,6)) (add45 z (1,5)) z :=
  lipNode107_5_19 fit

#print axioms lipHub107_5_2_1
theorem lipHub107_5_2_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (-1,6)) (add45 z (2,5)) z :=
  lipNode107_5_20 fit

#print axioms lipHub107_5_2_2
theorem lipHub107_5_3_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,6)) (add45 z (1,5)) z :=
  lipNode107_5_23 fit

#print axioms lipHub107_5_3_1
theorem lipHub107_5_3_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,6)) (add45 z (2,5)) z :=
  lipNode107_5_24 fit

#print axioms lipHub107_5_3_2
theorem lipHub107_5_3_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (0,6)) (add45 z (3,5)) z :=
  lipNode107_5_30 fit

#print axioms lipHub107_5_3_3
theorem lipHub107_5_4_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,6)) (add45 z (2,5)) z :=
  lipNode107_5_26 fit

#print axioms lipHub107_5_4_2
theorem lipHub107_5_4_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (1,6)) (add45 z (3,5)) z :=
  lipNode107_5_27 fit

#print axioms lipHub107_5_4_3
theorem lipHub107_5_5_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 14 14 36) :
    Win n k (add45 z (2,6)) (add45 z (3,5)) z :=
  lipNode107_5_28 fit

#print axioms lipHub107_5_5_3
end OMA.S_oeis_a225551.SolUpper107
