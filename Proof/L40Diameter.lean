import L40Win

namespace OMA.S_oeis_a225551.SolLower40
open SolLower39

/-- Unconditional odd-board diameter bound, using the exact fixed
root of lower39 and the independently constructed winning witness. -/
theorem oddDiameter40 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    5*(n:ℤ)-23≤4*(a n:ℤ) :=
  diameterIfRootWins39 n size odd ⟨_,rootWin40 n size odd⟩

theorem oddDiameterInteger40 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    (5*n-20)/4≤a n := by
  have h := oddDiameter40 n size odd
  omega

theorem nineteen40 :
    18≤a 19 ∧ (5*19-20)/4=18 ∧ max (19-1) ((5*19-34)/4)=18 := by
  exact ⟨by simpa using oddDiameterInteger40 19 (by decide) (by decide),by decide,by decide⟩

theorem twentyOne40 :
    21≤a 21 ∧ (5*21-20)/4=21 ∧ max (21-1) ((5*21-34)/4)=20 := by
  exact ⟨by simpa using oddDiameterInteger40 21 (by decide) (by decide),by decide,by decide⟩

#check oddDiameter40
#check oddDiameterInteger40
#check nineteen40
#check twentyOne40
#print axioms oddDiameter40
#print axioms oddDiameterInteger40
#print axioms nineteen40
#print axioms twentyOne40
end OMA.S_oeis_a225551.SolLower40
