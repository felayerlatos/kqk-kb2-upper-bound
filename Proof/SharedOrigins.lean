import SharedOpening
namespace OMA.S_oeis_a225551.Shared

/-- Plug only the shared exit into the two full-reply opening roots.
Other first replies remain explicit hypotheses with the same true clock. -/
theorem origins {n : ℕ} (size : 10 ≤ n) (e : ℤ) (off : e=0 ∨ e=1)
    (early : Early n (((n+1)/2 : ℕ):ℤ) (4+(n%2:ℕ))) :
    let t : ℤ:=((n+1)/2 : ℕ)
    let T:=2*n-3-n/2
    (∀ b, CenterEntry.FarReply t e b → b≠(t-1,t) → Win n (T-1) (0,0) (t+2,t+1) b) →
    Start n (0,0) (1,0) (t,t+e) ∧ Win n T (0,0) (1,0) (t,t+e) := by
  dsimp only
  intro other
  have p:=CenterEntry.farCut (n:=n) (by omega) e off
  refine ⟨p.1,p.2 ?_⟩
  intro b h
  by_cases atShared : b=((((n+1)/2 : ℕ):ℤ)-1,(((n+1)/2 : ℕ):ℤ))
  · subst b;exact shared size early
  · exact other b h atShared
#print axioms origins
end OMA.S_oeis_a225551.Shared