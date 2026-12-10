import L70Trace

namespace OMA.S_oeis_a225551.SolLower70
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68

theorem actualTravel70 {n j Z : ℕ} {A P C w q b : P45}
    (history : RootLine38 n A P C j Z w q b) (s : Side42) :
    sideDist42 n s A-(j:ℤ)≤sideDist42 n s w := by
  induction history with
  | nil => simp
  | @king j z w q b U f _ mv _ _ ih =>
    have move := whiteSide42 s mv
    omega
  | queen _ _ _ _ _ ih => exact ih

/-- One possible endpoint interface for later blocks with a true
floor loan, rather than just a cold stock layer. If all endpoint
loans are at most D, the quarter inequality loses at most 8D.
The approach and thinning tests are on the same actual cut. -/
theorem quarterEndpoint70 {n T J Z P K : ℕ} {A Q0 B0 w q b : P45} {M F R debt : R45}
    {e m D C : ℤ}
    (nn : 2≤n) (history : RootLine38 n A Q0 B0 J Z w q b)
    (time : J+Z+K=T) (st : Start n w q b) (win : Win n K w q b)
    (initial : ∀ s, e≤sideDist42 n s A) (base : ∀ s, m≤M s)
    (bill : Bill68 M F R Z P)
    (loan : ∀ s, 0≤debt s ∧ debt s≤D)
    (_held : floors45 n (fun s => F s-debt s) b)
    (thin : ∃ s, F s-debt s≤1) (share : 4*(P:ℤ)≤3*(Z:ℤ)+C) :
    15*e+8*m-27≤15*(T:ℤ)+C+8*D := by
  obtain ⟨a,edge⟩ := thin
  obtain ⟨s,possible⟩ := hasEligible42 nn st win
  have cost := bill.2.2.2 a
  have fair := (bill.2.1 a).2
  have first := base a
  have due := (loan a).2
  have travel := actualTravel70 history s
  have begin := initial s
  have early := possible.2
  omega

#print axioms actualTravel70
#print axioms quarterEndpoint70
end OMA.S_oeis_a225551.SolLower70