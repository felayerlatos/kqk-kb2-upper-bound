module
public import L12Baffle
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false

local macro "geo" : tactic =>
  `(tactic| (simp [south,coreFrame,Frame4.identity,N,tr,OnBoard,Edge,SolLower10.Free,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- Both seats in the actual elbow rear pair are two layers deeper
    than the merely necessary s. Keep those two extra units on the
    same continuation rather than resetting to the older cap. -/
theorem elbowDeepRear {s : ℕ} {p U : P} (openSeats : Elbow p)
    (m : WMove (N s) (DW s) (place s p) (DM s) U (place s p))
    (zero : pathDebt (center s) U 4=0) :
    BMove (N s) U (place s p) (DM s) (DL s) ∧
      Rear s ((s:ℤ)+6) (-2) ((s:ℤ)+2) 4 2 U (place s p) (DL s) ∧ |U.1-((s:ℤ)+4)|≤2 := by
  obtain ⟨r,g,x⟩ := elbowRear openSeats m zero
  obtain ⟨a,col,off⟩ := openSeats.partner
  refine ⟨r,⟨⟨by omega,by omega,?_,g.fence.sep,by omega⟩,g.clock,by omega⟩,x⟩
  change Pair (N s) ((s:ℤ)+2) ((s:ℤ)+6) (place s p) (DL s)
  exact ⟨place s (a,6),by geo,by geo,liftOff openSeats.lower,
    by geo,by geo,by geo,liftOff off⟩

#print axioms elbowDeepRear
end OMA.S_oeis_a225551.SolLower12
