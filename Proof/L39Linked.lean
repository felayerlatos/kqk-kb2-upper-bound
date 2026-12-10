import L39Archive

namespace OMA.S_oeis_a225551.SolLower39

open KnightRun Shared SolLower1 SolLower38

theorem interiorLinked39 (n : ℕ) : InteriorAt38 n := by
  intro k w q b e g big room we be bb qb neq gap safe win
  exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.interiorCapped
    big room we be bb qb neq gap safe win

theorem highWallLinked39 (n : ℕ) : HighWallAt38 n := by
  intro k w q b l big bb cx cy reserve gap
  exact OMA.S_oeis_a225551.RefugeBridge.centre_reserve_no_win big bb cx cy reserve gap

/-- n-form of the lower bound for the fixed root, with the two
previous endgame interfaces discharged. Win is not asserted here. -/
theorem rootBudget39 {n k : ℕ} (size : 9≤n) (odd : n%2=1)
    (win : Win n k (0,0) (1,0) (((n/2:ℕ):ℤ)+1,((n/2:ℕ):ℤ)+1)) :
    5*(n:ℤ)-23≤4*(k:ℤ) := by
  have lower := originalRootBudget38 (n:=n) (L:=((n/2:ℕ):ℤ))
    (interiorLinked39 n) (highWallLinked39 n) (by omega) (by omega) win
  omega

#check rootBudget39
#print axioms interiorLinked39
#print axioms highWallLinked39
#print axioms rootBudget39
end OMA.S_oeis_a225551.SolLower39
