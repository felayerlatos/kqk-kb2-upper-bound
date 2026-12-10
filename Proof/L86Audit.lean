import L85Diameter

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower40 SolLower42 SolLower85

set_option linter.unnecessarySeqFocus false

def auditedBK86 (n : ℕ) : ℤ × ℤ :=
  ((((n+1)/2:ℕ):ℤ),(((n+1)/2:ℕ):ℤ))

/-- Independent check of the actual zero-based positions, not an
alias for the certified Start theorem used in lower85. -/
theorem auditStart86 (n : ℕ) (size : 19≤n) (odd : n%2=1) :
    Start n (0,0) (1,0) (auditedBK86 n) := by
  refine ⟨?_,?_,?_,by decide,?_,?_,?_,?_⟩
  · simp [OnBoard]; omega
  · simp [OnBoard]; omega
  · simp [OnBoard,auditedBK86]; omega
  · simp [auditedBK86,Prod.ext_iff]; omega
  · simp [auditedBK86,Prod.ext_iff]; omega
  · simp [auditedBK86,KAdj,Prod.ext_iff,abs_le]; omega
  · apply centre_not_attacked
    simp [auditedBK86,DefenseLine]; omega

theorem auditMoves86 (n k : ℕ) (w q b : ℤ × ℤ) :
    Win n (k+1) w q b ↔
    ∃ U Q, WMove n w q b U Q ∧ (Attacked U Q b ∨ ∃ f,BMove n U Q b f) ∧
      ∀ f,BMove n U Q b f → f≠Q ∧ Win n k U Q f := by
  rfl

theorem auditValue86 (n : ℕ) :
    a n = sSup {k : ℕ | ∃ w q b, Start n w q b ∧ IsLeast {j : ℕ | Win n j w q b} k} := rfl

theorem auditFixed86 (n : ℕ) (odd : n%2=1) : fixedBlack39 n=auditedBK86 n := by
  simp [fixedBlack39,auditedBK86,Prod.ext_iff]; omega

theorem auditRoot86 (n : ℕ) (size : 19≤n) (odd : n%2=1) :
    (∃ k, Win n k (0,0) (1,0) (auditedBK86 n)) ∧
    (∀ T, Win n T (0,0) (1,0) (auditedBK86 n) → 5*(n:ℤ)-15≤4*(T:ℤ)) := by
  have eq := auditFixed86 n odd
  refine ⟨⟨_,eq ▸ rootWin40 n (by omega) odd⟩,?_⟩
  intro T h
  let L := n/2
  have board : 2*L+1=n := by dsimp [L];omega
  have bb : 9≤L := by dsimp [L];omega
  have fixed : orig38 (L:ℤ)=auditedBK86 n := eq
  have w : Win (2*L+1) T (0,0) (1,0) (orig38 (L:ℤ)) := by rw [board,fixed]; exact h
  have v := rootClock85 bb w
  omega

theorem auditResidues86 (m : ℕ) :
    (5≤m → 5*m-2≤a (4*m+1)) ∧ (4≤m → 5*m≤a (4*m+3)) := by
  constructor
  · intro h
    have t := (diameter85 (4*m+1) (by omega) (by omega)).1
    omega
  · intro h
    have t := (diameter85 (4*m+3) (by omega) (by omega)).1
    omega

theorem auditEndpoints86 : 20≤a 19 ∧ 23≤a 21 ∧ 25≤a 23 ∧ 28≤a 25 := by
  have a := (auditResidues86 4).2 (by decide)
  have b := (auditResidues86 5).1 (by decide)
  have c := (auditResidues86 5).2 (by decide)
  have d := (auditResidues86 6).1 (by decide)
  exact ⟨a,b,c,d⟩

#check rootClock85
#check diameter85
#check diameterResidue185
#check oddResidueGain85
#print axioms rootClock85
#print axioms diameter85
#print axioms diameterResidue185
#print axioms oddResidueGain85
#print axioms auditStart86
#print axioms auditRoot86
#print axioms auditMoves86
#print axioms auditValue86
#print axioms auditResidues86
#print axioms auditEndpoints86
end OMA.S_oeis_a225551.SolLower86

