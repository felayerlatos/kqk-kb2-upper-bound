import L86Paired
import L85King

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower71
  SolLower72 SolLower82 SolLower85

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- The deeper reply that lower85 already chooses at the normal
King crossover actually supplies a FundedCut on the original
tail budget. No separate play or manufactured ending is needed. -/
theorem selectedDeepCut86 {l k : ℕ} {w : P45} (big : 9≤l)
    (st : Start (2*l+1) w (1,0) (loc72 l deepB85))
    (win : Win (2*l+1) k w (1,0) (loc72 l deepB85)) :
    Nonempty (FundedCut82 (2*l+1) k w (1,0) (loc72 l deepB85) (uf71 ((l:ℤ)-3))) := by
  have hot := keepDeep85 big k w
  have eq : uf71 ((l:ℤ)-2)=(fun a=>uf71 ((l:ℤ)-3) a+1) := by
    funext a
    simp [uf71]
    omega
  rw [eq] at hot
  exact fundOne82 (by intro a;simp [uf71];omega) (by simp [uf71,width45];omega) hot st win

/-- Near the old diagonal root clock, the selected winning tail
would require linearly many fast productive gaps. The number
49 is a constant, not a bound that grows with n. -/
theorem needFastAtOldCross86 {l j k : ℕ} {w : P45} {delta : ℤ} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : 2*(l:ℤ)≤w.1+w.2)
    (short : 2*((j+k:ℕ):ℤ)≤5*(l:ℤ)-5+delta)
    (st : Start (2*l+1) w (1,0) (loc72 l deepB85))
    (win : Win (2*l+1) k w (1,0) (loc72 l deepB85)) :
    ∃ c : FundedCut82 (2*l+1) k w (1,0) (loc72 l deepB85) (uf71 ((l:ℤ)-3)),
      ∃ s r, Eligible42 (2*l+1) c.cut.k c.cut.w c.cut.b s ∧
        Marks86 (2*l+1) s w (1,0) (loc72 l deepB85) r c.cut.w c.cut.q c.cut.b ∧
        (l:ℤ)-49-21*delta+34*tempoLoss86 c.cut s≤6*(fast86 3 r:ℤ) := by
  obtain ⟨c⟩ := selectedDeepCut86 big st win
  obtain ⟨s,r,can,played,h⟩ := fastAtKingCross86 c.cut big cap sum
  exact ⟨c,s,r,can,played,by omega⟩

#print axioms selectedDeepCut86
#print axioms needFastAtOldCross86
end OMA.S_oeis_a225551.SolLower86

