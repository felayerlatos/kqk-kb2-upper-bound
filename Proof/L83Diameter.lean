import L83NE
import L83King
import L40Diameter

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower40 SolLower82
open private least39 isLeast39 depths39 boundDepth39 from L39Scope

/-- No case is excluded by hypothesis: for a too-short win the
existing root map leaves only these two King starts or the NE
Queen. The new same-clock policies cover all three. -/
theorem rootClock83 {l T : ℕ} (big : 9≤l)
    (win : Win (2*l+1) T (0,0) (1,0) (orig38 (l:ℤ))) :
    5*(l:ℤ)-6≤2*(T:ℤ) := by
  cases T with
  | zero => exact win.elim
  | succ k =>
    by_contra! short
    obtain ⟨W,choice,m,all⟩ := reduceToKings83 big (by omega) (Or.inr short) win
    have lower := firstKings83 big choice m all
    omega

theorem rootClockParity83 {l T : ℕ} (big : 9≤l) (odd : l%2=1)
    (win : Win (2*l+1) T (0,0) (1,0) (orig38 (l:ℤ))) :
    5*(l:ℤ)-5≤2*(T:ℤ) := by
  have h := rootClock83 big win
  omega

/-- Registration uses the already constructed finite win from
this exact root. Finite-table data are not used by this theorem. -/
theorem diameter83 (n : ℕ) (size : 19≤n) (odd : n%2=1) :
    5*(n:ℤ)-17≤4*(a n:ℤ) ∧ (5*n-15)/4≤a n := by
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
  have wr : Win (2*l+1) k (0,0) (1,0) (orig38 (l:ℤ)) := by
    rw [board,←same]
    exact wr0
  have low := rootClock83 big wr
  omega

theorem diameterResidue383 (m : ℕ) (big : 4≤m) :
    5*m≤a (4*m+3) ∧ (5*(4*m+3)-17)/4+1=5*m := by
  have h := (diameter83 (4*m+3) (by omega) (by omega)).2
  omega

theorem oddResidueGain83 (n : ℕ) (size : 19≤n) (odd : n%2=1) :
    (5*n-15)/4≤a n ∧ (5*n-15)/4=(5*n-17)/4+(if n%4=3 then 1 else 0) := by
  refine ⟨(diameter83 n size odd).2,?_⟩
  by_cases parity : n%4=3 <;> simp [parity] <;> omega

#print axioms rootClock83
#print axioms rootClockParity83
#print axioms diameter83
#print axioms diameterResidue383
#print axioms oddResidueGain83
end OMA.S_oeis_a225551.SolLower83
