import L89KingClock

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower69 SolLower71 SolLower72 SolLower85

/-- For any stage at spent L+delay+u, when the literal
lower88 inequality lacks time. Only u=10 is that exact
geometric entrance; the earlier counts are NOT remounts. -/
theorem stageMissingOdd89 (m u : ℤ) :
    (¬2*(rootClock89 (2*m+1)-(2*m+1+u))+24≤3*(2*m+1)) ↔ 46+39*(u-9)≤m := by
  unfold rootClock89
  omega

theorem stageMissingEven89 (m u : ℤ) :
    (¬2*(rootClock89 (2*m)-(2*m+1+u))+24≤3*(2*m)) ↔ 105+39*(u-9)≤m := by
  unfold rootClock89
  omega

def centreCap89 (l : ℤ) : ℤ := (5*l-4)/2

theorem improvedCentreGapOdd89 (m : ℤ) :
    rootClock89 (2*m+1)-centreCap89 (2*m+1)=(m-46)/39 := by
  unfold rootClock89 centreCap89
  omega

theorem improvedCentreGapEven89 (m : ℤ) :
    rootClock89 (2*m)-centreCap89 (2*m)=(m-66)/39 := by
  unfold rootClock89 centreCap89
  omega

theorem newCentreGapFirst89 (m : ℤ) :
    (0<rootClock89 (2*m+1)-centreCap89 (2*m+1) ↔ 85≤m) ∧
    (0<rootClock89 (2*m)-centreCap89 (2*m) ↔ 105≤m) := by
  rw [improvedCentreGapOdd89,improvedCentreGapEven89]
  omega

theorem actualCentreAtTarget89 {l T K : ℕ} (big : 13≤l)
    (target : (T:ℤ)=rootClock89 (l:ℤ)) (time : T=l+K)
    (fit : rootClock89 (l:ℤ)≤centreCap89 (l:ℤ)) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) l 0
      ((l:ℤ),(l:ℤ)) (1,0) (loc72 l deepB85) ∧
    ¬Win (2*l+1) K (loc72 l (0,0)) (1,0) (loc72 l (1,2)) := by
  apply realCentreCut89 big time
  · unfold rootClock89 at target
    omega
  · unfold centreCap89 at fit
    omega

#print axioms stageMissingOdd89
#print axioms stageMissingEven89
#print axioms newCentreGapFirst89
#print axioms actualCentreAtTarget89
end OMA.S_oeis_a225551.SolLower89
