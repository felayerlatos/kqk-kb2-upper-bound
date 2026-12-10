import FourthRoot
import U109Lower

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper109 FourthRecovery

theorem loosenGoal {t j : ℕ} {a : Local98} (budget : j≤a.j) (X : Goal109 t a) :
    Goal109 t {a with j:=j} := by
  change Win (board98 t) (3*t-j) (a.s,a.s) (at98 t a.q) (at98 t a.b)
  exact liftBudget X (show 3*t-a.j≤3*t-j from by omega)

theorem swapGoal {t : ℕ} {a : Local98} (X : Goal109 t a) :
    Goal109 t ⟨a.s,a.j,a.q.swap,a.b.swap⟩ := by
  simpa [Goal109,Prod.swap,at98,add45] using (swapWin X)

#print axioms loosenGoal
#print axioms swapGoal
end OMA.S_oeis_a225551.FifthRecovery
