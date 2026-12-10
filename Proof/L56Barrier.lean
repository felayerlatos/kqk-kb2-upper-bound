import L56Repeat

namespace OMA.S_oeis_a225551.SolLower56
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

local macro "geo56" : tactic =>
  `(tactic| (simp [sb52,loc45,RepeatTrap56,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- The long downward queen move is the diagnostic branch in
which no choice among the immediate replies avoids the prepared
west-down seat. It is still not a mate certificate. -/
theorem forcedDeepDrop56 {n g : ℕ} {L c : ℤ} {f : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1) :
    BMove n (sb52 L g (c,2)) (sb52 L g (c+1,-2)) (sb52 L g (c,0)) f ↔
      f=sb52 L g (c-1,-1) := by
  have trap : RepeatTrap56 c (c+1,-2) := Or.inr (Or.inl rfl)
  obtain ⟨m,rep⟩ := tripleActual56 bd wide xmin xmax trap
  have norm : coord53 L g (sb52 L g (c+1,-2))=(c+1,-2) := by simp [coord53];geo56
  constructor
  · intro r
    have all := (protectedTriple56 bd wide xmin xmax m).2 (by rw [norm];exact trap)
    have low := all _ r
    have hop := r.2.1
    by_contra! no
    have adj : KAdj (sb52 L g (c+1,-2)) f := by geo56
    have nc : f≠sb52 L g (c+1,-2) := by geo56
    exact (r.2.2.2.2.resolve_left nc) (nearQueen46 adj)
  · intro eq
    rw [eq]
    exact rep

private theorem diagAgainstRise56 (L : ℤ) (g : ℕ) (c : ℤ) :
    Attacked (sb52 L g (c-1,1)) (sb52 L g (c+1,-2)) (sb52 L g (c-1,0)) := by
  refine ⟨(-1,1),by decide,2,by decide,by geo56,?_⟩
  intro i lo hi eq
  geo56

/-- After the explicit west-down answer to any of the three
reseals, a common King move denies *every* rank-zero return.
Thus the two-step recovery cannot simply be repeated. -/
theorem commonNoRise56 {n g : ℕ} {L c : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (trap : RepeatTrap56 c q) :
    let W := sb52 L g (c,2)
    let U := sb52 L g (c-1,1)
    let Q := sb52 L g q
    let B := sb52 L g (c-1,-1)
    WMove n W Q B U Q ∧
    ∀ f, BMove n U Q B f → f.2<(sb52 L g (c,0)).2 := by
  dsimp only
  refine ⟨Or.inl ⟨rfl,by geo56,by geo56,?_,by geo56,by geo56⟩,?_⟩
  · rcases trap with z|z|z <;> subst q <;> geo56
  intro f rep
  have hop := rep.2.1
  have sep := rep.2.2.2.1
  by_contra! h
  have y : f.2=(sb52 L g (c,0)).2 := by geo56
  have x : f.1=(sb52 L g (c-1,0)).1 := by
    by_contra! no
    exact sep (by geo56)
  have pos : f=sb52 L g (c-1,0) := by geo56
  subst f
  rcases trap with z|z|z <;> subst q
  · have a : Attacked (sb52 L g (c-1,1)) (sb52 L g (c,1)) (sb52 L g (c-1,0)) :=
      nearQueen46 (by geo56)
    exact (rep.2.2.2.2.resolve_left (by geo56)) a
  · exact (rep.2.2.2.2.resolve_left (by geo56)) (diagAgainstRise56 L g c)
  · exact (rep.2.2.2.2.resolve_left (by geo56))
      (sameRow49 (by geo56) (by geo56) (by geo56))

#print axioms forcedDeepDrop56
#print axioms commonNoRise56
end OMA.S_oeis_a225551.SolLower56

