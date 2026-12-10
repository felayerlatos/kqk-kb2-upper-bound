import L39Scope

namespace OMA.S_oeis_a225551.SolLower39

/-- The fixed-root budget is a genuine improvement only beyond the
finite endpoints of the existing, independent n-1 diameter bound. -/
theorem againstCorner39 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    (((5*n-20)/4<n-1) ↔ n≤15) ∧
    (((5*n-20)/4=n-1) ↔ n=17 ∨ n=19) ∧
    ((n-1<(5*n-20)/4) ↔ 21≤n) :=
  ⟨by omega,by omega,by omega⟩

/-- Compare both previously proved general bounds.  This is arithmetic,
not a new unconditional lower bound for the diameter. -/
theorem againstPublished39 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    max (n-1) ((5*n-34)/4)<(5*n-20)/4 ↔ 21≤n := by
  have corner := (againstCorner39 n size odd).2.2
  have slope := (compareBounds39 n size odd).2
  rw [max_lt_iff,corner]
  constructor
  · exact And.left
  · intro front
    refine ⟨front,?_⟩
    split at slope <;> omega

theorem targetGap39 (L : ℕ) (big : 4≤L) :
    3*L-1=(5*(2*L+1)-20)/4+(L+7)/2 := by omega

#check againstPublished39
#print axioms againstCorner39
#print axioms againstPublished39
#print axioms targetGap39
end OMA.S_oeis_a225551.SolLower39
