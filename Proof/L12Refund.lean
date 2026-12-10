module
public import L12Elbow
public import L12High
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false

local macro "geo" : tactic =>
  `(tactic| (simp [south,coreFrame,Frame4.identity,N,tr,OnBoard,Edge,SolLower10.Free,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- The exact forced WEST-LOW loss at J=5, Z=2, P=0 (not the
    older J=6 paid endpoint). The chosen actual reply retains a
    rear pair and the horizontal slack needed to refund C=1. -/
theorem westLowRefundEntry {s : ℕ} (big : 2≤s) :
    BMove (N s) (PSplit s) (PQueen s) (PLow s) (place s (-1,6)) ∧
      Rear s ((s:ℤ)+7) 1 ((s:ℤ)-1) 5 2 (PSplit s) (PQueen s) (place s (-1,6)) ∧
      |(PSplit s).1-((s:ℤ)+4)|≤(5:ℤ)-2 := by
  refine ⟨(paidBreachReplies (by omega) _).mpr (Or.inl rfl),
    ⟨⟨by omega,by omega,⟨(south s).toFun (PLow s),by geo⟩,by geo,?_⟩,by omega,by omega⟩,?_⟩
  · rw [shiftedDebt,show pathDebt (4,4) (1,9) 5=0 by decide]
    omega
  · simp [tr,abs_le] <;> omega

/-- The delayed arm of the protected two-queen loss can also use the
    same direct rear refund instead of beginning another unpaid account. -/
theorem protectedRefundEntry {s : ℕ} (big : 2≤s) :
    BMove (N s) (place s (1,10)) (CQ s) (CL s) (place s (-2,8)) ∧
      Rear s ((s:ℤ)+8) 1 ((s:ℤ)-2) 6 3 (place s (1,10)) (CQ s) (place s (-2,8)) ∧
      |(place s (1,10)).1-((s:ℤ)+4)|≤(6:ℤ)-2 := by
  refine ⟨replyOffRay (by geo) (by geo) (by geo) (by geo),
    ⟨⟨by omega,by omega,⟨(south s).toFun (CL s),by geo⟩,by geo,?_⟩,by omega,by omega⟩,?_⟩
  · rw [shiftedDebt,show pathDebt (4,4) (1,10) 6=0 by decide]
    omega
  · simp [tr,abs_le] <;> omega

/-- On the immediate protected arm, one more zero-debt forward move
    takes it to the same rear geometry. This is instead of demanding
    a reverse before the defended pair has actually passed the king. -/
theorem protectedForwardEntry {s : ℕ} {V : P} (big : 2≤s)
    (m : WMove (N s) (C2U s) (CQ s) (place s (-2,8)) V (CQ s))
    (zero : pathDebt (center s) V 6=0) :
    BMove (N s) V (CQ s) (place s (-2,8)) (CL s) ∧
      Rear s ((s:ℤ)+8) 1 ((s:ℤ)-2) 6 3 V (CQ s) (CL s) ∧
      |V.1-((s:ℤ)+4)|≤(6:ℤ)-2 := by
  have k := (sameQueenKing m).1
  simp [KAdj,abs_le,tr] at k
  have row : V.2=(s:ℤ)+10 := by
    by_contra bad
    have bound : spread (center s) V≤5 := by
      simp [spread,tr,max_le_iff,abs_le]
      omega
    unfold pathDebt at zero
    omega
  refine ⟨replyOffRay (by geo) (by geo) (by geo) (by geo),
    ⟨⟨by omega,by omega,⟨(south s).toFun (place s (-2,8)),by geo⟩,by geo,by omega⟩,
      by omega,by omega⟩,?_⟩
  rw [abs_le]
  omega

#print axioms westLowRefundEntry
#print axioms protectedRefundEntry
#print axioms protectedForwardEntry
end OMA.S_oeis_a225551.SolLower12
