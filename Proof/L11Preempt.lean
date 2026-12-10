module
public import L11Phase
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false

local macro "geo" : tactic =>
  `(tactic| (simp [west,Frame4.transpose,tr,N,OnBoard,Edge,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- There is a legal earlier black choice which flips the phase
    of the high short pair. For the 7/8 pair it avoids the specific
    high-seat traps immediately after two king turns. -/
theorem shortMountLow {s : ℕ} {p : P} {k : ℤ} (row : k=6 ∨ k=7)
    (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1)) :
    BMove (N s) (W0 s) (place s p) (B0 s) (place s (0,k)) ∧
      Fence s (west s) (s:ℤ) 0 (s:ℤ) 2 2 (W0 s) (place s p) (place s (0,k)) := by
  refine ⟨replyOffRay (by geo) (by geo) (by geo) (liftOff lo),
    ⟨by omega,by omega,⟨(west s).toFun (place s (0,k+1)),by geo,by geo,westOff lo,
      by geo,by geo,by geo,westOff hi⟩,by geo,?_⟩⟩
  rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide]
  omega

/-- On the two-king prefix which reached either named high-seat
    counterexample, the flipped phase ends at a lower old seat. -/
theorem lowThenHighThenLow {s : ℕ} {p U V : P} {k : ℤ} (row : k=6 ∨ k=7)
    (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (first : WMove (N s) (W0 s) (place s p) (place s (0,k)) U (place s p))
    (within : (s:ℤ)+2≤V.1) :
    BMove (N s) U (place s p) (place s (0,k)) (place s (0,k+1)) ∧
      BMove (N s) V (place s p) (place s (0,k+1)) (place s (0,k)) := by
  have a := (sameQueenKing first).1
  have x : (s:ℤ)+2≤U.1 := by simp [KAdj,abs_le,tr] at a;omega
  exact ⟨replyOffRay (by geo) (by geo) (by geo) (liftOff hi),
    replyOffRay (by geo) (by geo) (by geo) (liftOff lo)⟩

#print axioms shortMountLow
#print axioms lowThenHighThenLow
end OMA.S_oeis_a225551.SolLower11
