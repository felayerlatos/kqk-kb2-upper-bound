import L85King
import L83Diameter

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower40 SolLower41 SolLower42 SolLower45
  SolLower74 SolLower82 SolLower83 SolLower84
open private least39 isLeast39 depths39 boundDepth39 from L39Scope

/-- Every first White move is covered on the same original clock:
the already rejected root rays, the NE Queen, and both King starts. -/
theorem rootClock85 {l T : ℕ} (big : 9≤l)
    (win : Win (2*l+1) T (0,0) (1,0) (orig38 (l:ℤ))) :
    5*(l:ℤ)-5≤2*(T:ℤ) := by
  by_cases even : l%2=0
  · have mb : 10≤l := by omega
    by_contra! short
    cases T with
    | zero => exact win.elim
    | succ k =>
      obtain ⟨W,start,m,all⟩ := reduceToKings85 mb even short win
      have good := firstKings85 mb start m all
      omega
  · exact rootClockParity83 big (by omega) win

/-- The fixed root is already known to be winning in finite time.
Thus its least finite DTM witnesses a lower bound for the maximum. -/
theorem diameter85 (n : ℕ) (size : 19≤n) (odd : n%2=1) :
    5*(n:ℤ)-15≤4*(a n:ℤ) ∧ (5*n-12)/4≤a n := by
  let l := n/2
  have board : 2*l+1=n := by dsimp [l];omega
  have big : 9≤l := by dsimp [l];omega
  have same : fixedBlack39 n=orig38 (l:ℤ) := rfl
  have wins : ∃ k, Win n k (0,0) (1,0) (fixedBlack39 n) :=
    ⟨_,rootWin40 n (by omega) odd⟩
  have least := isLeast39 wins
  have witness : least39 n (0,0) (1,0) (fixedBlack39 n) ∈ depths39 n :=
    ⟨_,_,_,rootLegal39 n (by omega) odd,least⟩
  let k := least39 n (0,0) (1,0) (fixedBlack39 n)
  have up := le_csSup (boundDepth39 n) witness
  change k ≤ a n at up
  have wr0 : Win n k (0,0) (1,0) (fixedBlack39 n) := least.1
  have wr : Win (2*l+1) k (0,0) (1,0) (orig38 (l:ℤ)) := by rw [board,←same];exact wr0
  have low := rootClock85 big wr
  omega

theorem diameterResidue185 (m : ℕ) (big : 5≤m) :
    5*m-2≤a (4*m+1) ∧ (5*(4*m+1)-15)/4+1=5*m-2 := by
  have h := (diameter85 (4*m+1) (by omega) (by omega)).2
  omega

theorem oddResidueGain85 (n : ℕ) (size : 19≤n) (odd : n%2=1) :
    (5*n-12)/4≤a n ∧ (5*n-12)/4=(5*n-15)/4+(if n%4=1 then 1 else 0) := by
  refine ⟨(diameter85 n size odd).2,?_⟩
  by_cases h : n%4=1 <;> simp [h] <;> omega

#print axioms rootClock85
#print axioms diameter85
#print axioms diameterResidue185
#print axioms oddResidueGain85
end OMA.S_oeis_a225551.SolLower85

