import L43Orient

namespace OMA.S_oeis_a225551.SolLower43
open KnightRun Shared SolLower1 SolLower10 SolLower14 SolLower15 SolLower38 SolLower41 SolLower42
open private applyQuietQueen42 from L42Turn
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev lowWhite43 (L : ℤ) : P41 := (L-1,L-1)
abbrev lip43 (L : ℤ) : P41 := (L+4,L+1)
abbrev checkQ43 (L : ℤ) : P41 := (L+2,L+2)
abbrev westSeat43 (L : ℤ) : P41 := (L+3,L)

local macro "geoPivot43" : tactic =>
  `(tactic| (simp [Box43,Edge,OnBoard,KAdj,Apart,Free,DefenseLine,Prod.ext_iff,
      diag,turn43,abs_le] at * <;> omega))

theorem beforeBoxBreak43 {n H : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L) :
    Before42 n H (cw42 L) (2,0) (outer38 L) 1 1 0 false
      (lowWhite43 L) (qw42 L) (lip43 L) ∧ Box43 L (lip43 L) ∧
    WMove n (lowWhite43 L) (qw42 L) (lip43 L) (lowWhite43 L) (checkQ43 L) := by
  have rep : BMove n (cw42 L) (qw42 L) (outer38 L) (bs42 L) :=
    ⟨by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,
      Or.inr (centre_not_attacked (by geoPivot43))⟩
  have hist : Before42 n H (cw42 L) (2,0) (outer38 L) 0 1 0 true
      (cw42 L) (qw42 L) (bs42 L) :=
    Before42.nil.queen (by omega) (applyQuietQueen42 board big) (by geoPivot43) rep (by geoPivot43)
  have king : WMove n (cw42 L) (qw42 L) (bs42 L) (lowWhite43 L) (qw42 L) :=
    Or.inl ⟨rfl,by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43⟩
  have lip : BMove n (lowWhite43 L) (qw42 L) (bs42 L) (lip43 L) :=
    ⟨by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,
      Or.inr (centre_not_attacked (by geoPivot43))⟩
  refine ⟨hist.king (by omega) king lip (by geoPivot43),by geoPivot43,Or.inr ?_⟩
  refine ⟨rfl,by geoPivot43,by geoPivot43,by geoPivot43,(0,1),by decide,
    (L+2).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff] <;> omega
  · intro t _ _ wall
    simp [Prod.ext_iff] at wall <;> omega

/-- This is a real box failure, not just a ray certificate failing.
None of the other three old box squares is a legal response. -/
theorem forcesOut43 {n : ℕ} {L : ℤ} {f : P41}
    (r : BMove n (lowWhite43 L) (checkQ43 L) (lip43 L) f) : ¬Box43 L f := by
  intro box
  have adj := r.2.1
  have candidates :
      f=(L+3,L+1) ∨ f=(L+3,L+2) ∨ f=(L+4,L+2) := by geoPivot43
  have nq : f≠checkQ43 L := by geoPivot43
  have nope := r.2.2.2.2.resolve_left nq
  apply nope
  rcases candidates with rfl|rfl|rfl
  · refine ⟨(1,-1),by decide,1,by decide,by geoPivot43,?_⟩
    intro i lo hi _
    omega
  · refine ⟨(1,0),by decide,1,by decide,by geoPivot43,?_⟩
    intro i lo hi _
    omega
  · refine ⟨(1,0),by decide,2,by decide,by geoPivot43,?_⟩
    intro i lo hi hit
    simp [Prod.ext_iff] at hit <;> omega

/-- A single *actual* reply to this second Queen remounts a southwest
diagonal gate for no layer loss. The former seat is just a partner,
not a second Black move. There is no linear gap at this early exit. -/
theorem pivotsSouthwest43 {n : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) :
    BMove n (lowWhite43 L) (checkQ43 L) (lip43 L) (westSeat43 L) ∧
    DiagPair n (L-4) (2*L-3) (turn43 n true true (checkQ43 L))
      (turn43 n true true (westSeat43 L)) ∧
    diag (turn43 n true true (lowWhite43 L))=2*L+2 := by
  exact ⟨⟨by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,
      Or.inr (centre_not_attacked (by geoPivot43))⟩,
    ⟨turn43 n true true (lip43 L),⟨by geoPivot43,by geoPivot43,by geoPivot43,
      by geoPivot43,by geoPivot43⟩,by geoPivot43,by geoPivot43⟩,by geoPivot43⟩

theorem pivotBill43 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (win : Win n k (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    2*L-7≤(k:ℤ) ∨ 3*L-9≤2*(k:ℤ) := by
  have live : Start n (lowWhite43 L) (checkQ43 L) (westSeat43 L) :=
    ⟨by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,by geoPivot43,
      centre_not_attacked (by geoPivot43)⟩
  have ⟨_,pair,gap⟩ := pivotsSouthwest43 board big
  have budget := twoEdgeBudget43 (e:=L-1) (x:=2) (by omega : 5≤n) (by omega : 0≤L-4)
    pair (by omega) (by omega)
    (by intro s _; cases s <;> simp [sideDist42,turn43] <;> omega)
    (by
      intro s _ E N
      cases s
      · simp [sideDist42,turn43] <;> omega
      · exact (E rfl).elim
      · simp [sideDist42,turn43] <;> omega
      · exact (N rfl).elim)
    (turnStart43 true true live) (turnWin43 true true win)
  rcases budget with thin|ret
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

#check pivotsSouthwest43
#print axioms beforeBoxBreak43
#print axioms forcesOut43
#print axioms pivotsSouthwest43
#print axioms pivotBill43
end OMA.S_oeis_a225551.SolLower43
