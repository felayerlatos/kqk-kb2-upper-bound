module
public import L6Ledger
public import L6Queen
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower6
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false

private theorem forcedTravel {s : ℕ} {W b : P4} (hb : OnBoard (2*s+9) b)
    (edge : ¬Edge (2*s+9) 1 b) (near : spread W b≤2) :
    (s:ℤ)+2≤spread (center s) W := by
  have hx := abs_le.mp (max_le_iff.mp near).1
  have hy := abs_le.mp (max_le_iff.mp near).2
  have sx := abs_le.mp (le_max_left |W.1-(center s).1| |W.2-(center s).2|)
  have sy := abs_le.mp (le_max_right |W.1-(center s).1| |W.2-(center s).2|)
  change -spread (center s) W≤W.1-(center s).1 ∧ W.1-(center s).1≤spread (center s) W at sx
  change -spread (center s) W≤W.2-(center s).2 ∧ W.2-(center s).2≤spread (center s) W at sy
  dsimp [tr] at sx sy
  unfold OnBoard at hb
  unfold Edge at edge
  omega

abbrev PaidEnd.P {s T B0} {c : FeeCut s T B0} {p : FeeReply c} (e : PaidEnd p) :=
  pathDebt (center s) e.w e.j

/-- Counts immediately BEFORE the mating queen move. The fee cannot
    be paid by the mating move, since Black is already at a true edge.
    The signed direction of that edge is not chosen in advance. -/
theorem endFees {s T : ℕ} {B0 : P4} {c : FeeCut s T B0} {p : FeeReply c} (e : PaidEnd p) :
    e.W=e.w ∧ e.Q≠e.q ∧ 0≤e.P ∧
    (s:ℤ)+2+e.P≤e.j ∧
    (s:ℤ)+2≤2*(e.z:ℤ)+(if 0<e.P then 2 else 0) ∧
    3*(s:ℤ)+8+2*(e.P-(if 0<e.P then 1 else 0))≤2*(T:ℤ) := by
  obtain ⟨eq,nq,near⟩ := realMateGeometry (by omega) e.start e.move e.check e.none
  have travel := forcedTravel e.start.2.2.1 e.trueEdge near
  rw [eq] at travel
  have dist := e.travel
  have money := e.depthBill
  change (s:ℤ)+2≤2*(e.z:ℤ)+(if 0<e.P then 2 else 0) at money
  have spent := e.spent
  have debt0 : 0≤e.P := by unfold PaidEnd.P pathDebt; omega
  have debtTravel : (s:ℤ)+2+e.P≤e.j := by unfold PaidEnd.P pathDebt; omega
  refine ⟨eq,nq,debt0,debtTravel,money,?_⟩
  by_cases positive : 0<e.P
  · simp [positive] at money ⊢
    omega
  · simp [positive] at money ⊢
    omega

theorem terminalBudget {s T : ℕ} {B0 : P4} {c : FeeCut s T B0} {p : FeeReply c} (e : PaidEnd p) :
    3*(s:ℤ)+8≤2*(T:ℤ) := by
  obtain ⟨_,_,nonneg,_,_,bound⟩ := endFees e
  by_cases pos : 0<e.P <;> simp [pos] at bound <;> omega

/-- Local lower bound from any of the three reachable central entries.
    Only the historical oddReset proof is supplied as a separate seam.
    There is no two-square requirement on White's strategy. -/
theorem centralMateLedger {s T : ℕ} {i : ℤ} (reset : OddResetAt s) (lo : 2≤i) (hi : i≤4)
    (st : Start (2*s+9) (center s) (checkQ s) (tr s i 6))
    (win : Win (2*s+9) T (center s) (checkQ s) (tr s i 6)) :
    ∃ (c : FeeCut s T (tr s i 6)) (p : FeeReply c) (e : PaidEnd p),
      Fixed (2*s+9) (s:ℤ) c.Q c.k c.W p.f ∧
      3*(s:ℤ)+8+2*(e.P-(if 0<e.P then 1 else 0))≤2*(T:ℤ) := by
  obtain ⟨c⟩ := startToFee lo hi st win
  obtain ⟨p,h⟩ := oddSplice reset c
  obtain ⟨e⟩ := paidToMate reset p
  exact ⟨c,p,e,h,(endFees e).2.2.2.2.2⟩

theorem centralBudget {s T : ℕ} {i : ℤ} (reset : OddResetAt s) (lo : 2≤i) (hi : i≤4)
    (st : Start (2*s+9) (center s) (checkQ s) (tr s i 6))
    (win : Win (2*s+9) T (center s) (checkQ s) (tr s i 6)) :
    3*(s:ℤ)+8≤2*(T:ℤ) := by
  obtain ⟨_,_,e,_⟩ := centralMateLedger reset lo hi st win
  exact terminalBudget e

/-- If the first costly move fits the optional high window, use that
    actual answer instead of a reset answer. The saved credit is carried
    on this answer to the same eventual-mate ledger. -/
theorem mountedMateLedger {s T R : ℕ} {B0 : P4} (reset : OddResetAt s) (c : FeeCut s T B0)
    (F : Frame4 (2*s+9)) (pos : 0<R)
    (fit : OldMount (2*s+9) (s+2) R c.W c.b F) :
    ∃ (p : FeeReply c) (e : PaidEnd p), R=1 ∧ Edge (2*s+9) ((s:ℤ)+2) p.f ∧
      (∃ J Z, J+Z=1 ∧ Marked (2*s+9) (s+2) (F.toFun c.w) (F.toFun (checkQ s))
        (F.toFun c.b) J Z (F.toFun c.W) (F.toFun c.Q) (F.toFun p.f) ∧
        (F.toFun p.f).1≤(F.toFun c.b).1+(Z:ℤ)+1) ∧
      3*(s:ℤ)+8+2*(e.P-(if 0<e.P then 1 else 0))≤2*(T:ℤ) := by
  obtain ⟨p,one,g,J,Z,len,mk⟩ := highSplice c F pos fit
  obtain ⟨e⟩ := paidToMate reset p
  exact ⟨p,e,one,g,⟨J,Z,len,mk,(markedFacts fit.1 mk).2⟩,(endFees e).2.2.2.2.2⟩

#print axioms endFees
#print axioms centralMateLedger
#print axioms centralBudget
#print axioms mountedMateLedger
end OMA.S_oeis_a225551.SolLower6
