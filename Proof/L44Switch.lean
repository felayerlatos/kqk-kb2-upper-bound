import L44Vector

namespace OMA.S_oeis_a225551.SolLower44
open KnightRun Shared SolLower1 SolLower10 SolLower14 SolLower15 SolLower38 SolLower41 SolLower42 SolLower43
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def SW44 (L : ℤ) (w : P41) : Prop := w.1≤L-1 ∧ w.2≤L-1

local macro "geoSW44" : tactic =>
  `(tactic| (simp [SW44,Box43,Edge,OnBoard,KAdj,Apart,Free,DefenseLine,Prod.ext_iff,
      diag,turn43,abs_le] at * <;> omega))

/-- Physical squares, not a guessed future direction. It applies
to all four old Black seats and every White position in SW. -/
theorem southwestMount44 {n : ℕ} {L : ℤ} {w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (sw : SW44 L w) (cell : Box43 L b) :
    ∃ B, BMove n w (checkQ43 L) b B ∧ B≠checkQ43 L ∧
      DiagPair n (L-4) (2*L-3) (turn43 n true true (checkQ43 L)) (turn43 n true true B) := by
  have shape : TwoSeats n (L-4) (turn43 n true true (checkQ43 L))
      (turn43 n true true (westSeat43 L)) (turn43 n true true (lip43 L)) :=
    ⟨by geoSW44,by geoSW44,by geoSW44,by geoSW44,by geoSW44⟩
  by_cases lip : b=lip43 L
  · subst b
    exact ⟨westSeat43 L,⟨by geoSW44,by geoSW44,by geoSW44,by geoSW44,
      Or.inr (centre_not_attacked (by geoSW44))⟩,by geoSW44,
      turn43 n true true (lip43 L),shape,by geoSW44,by geoSW44⟩
  · exact ⟨lip43 L,⟨by geoSW44,by geoSW44,by geoSW44,by geoSW44,
      Or.inr (centre_not_attacked (by geoSW44))⟩,by geoSW44,
      turn43 n true true (westSeat43 L),twoSeatsSwap shape,by geoSW44,by geoSW44⟩

theorem southwestQueen44 {n : ℕ} {L : ℤ} {w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (sw : SW44 L w)
    (wOn : OnBoard n w) (cell : Box43 L b) :
    WMove n w (qw42 L) b w (checkQ43 L) := by
  refine Or.inr ⟨rfl,by geoSW44,by geoSW44,by geoSW44,(0,1),by decide,
    (L+2).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff] <;> omega
  · intro i lo hi wall
    simp [Prod.ext_iff] at wall
    geoSW44

def flipSide44 : Side42 → Side42
  | .west => .east
  | .east => .west
  | .south => .north
  | .north => .south

theorem flipDistance44 (n : ℕ) (w : P41) (s : Side42) :
    sideDist42 n s (turn43 n true true w)=sideDist42 n (flipSide44 s) w := by
  cases s <;> simp [turn43,sideDist42,flipSide44] <;> omega

def swReturn44 (L : ℤ) (w : P41) (s : Side42) : ℤ :=
  match s with
  | .west => 2*L+1-w.2
  | .south => 2*L+1-w.1
  | .east => 2*L-w.1
  | .north => 2*L-w.2

theorem flipReturn44 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (w : P41) (s : Side42) :
    returnDist43 n (2*L-3) s (turn43 n true true w)=swReturn44 L w (flipSide44 s) := by
  cases s <;> simp [returnDist43,swReturn44,turn43,flipSide44] <;> omega

/-- The post-switch bill in the ORIGINAL edge names and the original
elapsed White turns. Different candidate edges keep different clocks. -/
theorem southwestLedger44 {n k : ℕ} {L spent : ℤ} {w B : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (sw : SW44 L w)
    (pair : DiagPair n (L-4) (2*L-3) (turn43 n true true (checkQ43 L)) (turn43 n true true B))
    (st : Start n w (checkQ43 L) B) (win : Win n k w (checkQ43 L) B) :
    ∃ s, Eligible42 n k w B s ∧
      (paid44 n spent w s+(L-4)-2≤spent+(k:ℤ) ∨
        2*(spent+swReturn44 L w s)+(L-4)-7≤2*(spent+(k:ℤ))) := by
  have sep : 2*L-3+3≤diag (turn43 n true true w) := by geoSW44
  obtain ⟨s,ca,bb⟩ := fullVectorGate44 (t:=spent) (by omega : 5≤n) (by omega : 0≤L-4)
    pair sep (turnStart43 true true st) (turnWin43 true true win)
  refine ⟨flipSide44 s,by simpa only [Eligible42,flipDistance44] using ca,?_⟩
  simpa only [paid44,flipDistance44,flipReturn44 board] using bb

/-- Explicit common lower bound implied by the per-edge bill.
Both actual SW offsets can help the return, while only the faster
offset can reduce the initial earliest physical King distance. -/
theorem realSouthwestRate44 {n j k : ℕ} {L : ℤ} {w B : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (sw : SW44 L w) (path : Travel43 L j w)
    (pair : DiagPair n (L-4) (2*L-3) (turn43 n true true (checkQ43 L)) (turn43 n true true B))
    (st : Start n w (checkQ43 L) B) (win : Win n k w (checkQ43 L) B) :
    let t := min (L-w.1) (L-w.2)
    let T := L+(j:ℤ)+3+(k:ℤ)
    3*L-3≤T ∨ 5*L+2*(j:ℤ)+2*t-5≤2*T := by
  dsimp only
  obtain ⟨s,_,v|v⟩ := southwestLedger44 (spent:=L+(j:ℤ)+3) board big sw pair st win
  · have near : L-(j:ℤ)≤sideDist42 n s w := by
      cases s <;> simp [sideDist42,Travel43] at path ⊢ <;> omega
    exact Or.inl (by unfold paid44 at v; omega)
  · have h₁ : min (L-w.1) (L-w.2)≤L-w.1 := min_le_left ..
    have h₂ : min (L-w.1) (L-w.2)≤L-w.2 := min_le_right ..
    have ret : L+min (L-w.1) (L-w.2)≤swReturn44 L w s := by
      cases s <;> simp only [swReturn44] <;> omega
    exact Or.inr (by omega)

/-- At the actual second-Queen choice of a BoxCut, this ray class
can pick one reply before quantifying the tail. Its clock uses the
run's already paid time, not a new clock beginning at the gate. -/
theorem closeBoxRise44 {n H T₀ k : ℕ} {L : ℤ} (c : BoxCut43 n H T₀ L)
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (sw : SW44 L c.w)
    (clock : c.k=k+1)
    (all : ∀ B, BMove n c.w (checkQ43 L) c.b B → B≠checkQ43 L ∧ Win n k c.w (checkQ43 L) B) :
    ∃ B, BMove n c.w (checkQ43 L) c.b B ∧
      (3*L-3≤L+2+(T₀:ℤ) ∨
        5*L+2*(c.j:ℤ)+2*min (L-c.w.1) (L-c.w.2)-5≤2*(L+2+(T₀:ℤ))) := by
  obtain ⟨B,rep,noc,p⟩ := southwestMount44 board big sw c.cell
  have mv := southwestQueen44 board big sw c.st.1 c.cell
  have f := realSouthwestRate44 board big sw c.travel p (stepStart c.st mv rep noc) (all B rep).2
  have bill := c.time
  dsimp only at f
  rcases f with u|u
  · exact ⟨B,rep,Or.inl (by omega)⟩
  · exact ⟨B,rep,Or.inr (by omega)⟩

#check closeBoxRise44
#print axioms southwestMount44
#print axioms southwestLedger44
#print axioms realSouthwestRate44
#print axioms closeBoxRise44
end OMA.S_oeis_a225551.SolLower44
