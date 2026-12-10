import L58Frames

namespace OMA.S_oeis_a225551.SolLower58
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57
open private sameFile52 from L52Face
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

local macro "geo58" : tactic =>
  `(tactic| (simp [sb52,loc45,work58,sideDist42,Face52,Eligible42,DefenseLine,KAdj,
    Edge,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- The same local position, same queen move and same legal
replies do not have the same exit when H_E changes from 0
to 1. The lower East margin has to be carried with the seat. -/
theorem eastNotRetired58 {n g k : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+13≤L)
    (clk : (k:ℤ)=2*(L-(g:ℤ))-21) :
    let w:=sb52 L g (-3,0)
    let b:=sb52 L g (-1,-2)
    let Q:=sb52 L g (-3,-2)
    WMove n w (sb52 L g (-4,-1)) b w Q ∧
    (∃ f, BMove n w Q b f) ∧
    ∀ f, BMove n w Q b f → f≠Q ∧ (Face52 n k w Q f .east ↔ 20≤L-(g:ℤ)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by geo58,by geo58,by geo58,(1,-1),by decide,1,by decide,by geo58,?_⟩
    intro j a h r
    omega
  · exact ⟨sb52 L g (0,-3),
      ⟨by geo58,by geo58,by geo58,by geo58,Or.inr (centre_not_attacked (by geo58))⟩⟩
  · intro f r
    have hop := r.2.1
    have sep := r.2.2.2.1
    have ne : f≠sb52 L g (-3,-2) := by geo58
    have clear := r.2.2.2.2.resolve_left ne
    have dx : (sb52 L g (-1,-2)).1≤f.1 := by
      by_contra! lf
      by_cases hi : f.2=(sb52 L g (-2,-1)).2
      · exact sep (by geo58)
      · exact clear (nearQueen46 (by geo58))
    exact ⟨ne,by geo58⟩

/-- Choice-complete local pressure from an aligned contact.
It is translation-invariant. The first short Queen forces
one rank, and the legal follow-up King forces another, on
every legal reply. No claim of mate follows from those debts. -/
theorem paidThenFree58 {n : ℕ} {x y : ℤ} {f : P45}
    (rep : BMove n (x,y+2) (x,y+1) (x,y) f)
    (west : OnBoard n (x-1,y+1)) (east : OnBoard n (x+1,y+1)) :
    ∃ s : ℤ, (s= -1 ∨ s=1) ∧ f=(x+s,y-1) ∧
      WMove n (x,y+2) (x,y+1) f (x+s,y+1) (x,y+1) ∧
      (∀ z, BMove n (x+s,y+1) (x,y+1) f z → z.2=y-2) := by
  have hop := rep.2.1
  have sep := rep.2.2.2.1
  have nee : f≠(x,y+1) := by intro h;exact sep (by rw [h];geo58)
  have cl := rep.2.2.2.2.resolve_left nee
  have drop : f.2=y-1 := by
    by_contra! dif
    by_cases high : f.2=y+1
    · exact sep (by geo58)
    · exact cl (nearQueen46 (by geo58))
  have dx : f.1≠x := by
    intro eq
    have a : Attacked (x,y+2) (x,y+1) f := by
      refine ⟨(0,-1),by decide,2,by decide,by geo58,?_⟩
      intro j a h bad
      geo58
    exact cl a
  have ex : f=(x-1,y-1) ∨ f=(x+1,y-1) := by geo58
  obtain ⟨s,sg,ee⟩ : ∃ s : ℤ, (s= -1 ∨ s=1) ∧ f=(x+s,y-1) := by
    rcases ex with h|h
    · exact ⟨-1,Or.inl rfl,by simpa [sub_eq_add_neg] using h⟩
    · exact ⟨1,Or.inr rfl,h⟩
  subst f
  refine ⟨s,sg,rfl,?_,?_⟩
  · rcases sg with rfl|rfl <;>
      exact Or.inl ⟨rfl,by assumption,by geo58,by geo58,by geo58,by geo58⟩
  · intro z rr
    have h := rr.2.1
    have hx := rr.2.2.2.1
    have offQ : z≠(x,y+1) := by geo58
    have off := rr.2.2.2.2.resolve_left offQ
    by_contra! bad
    by_cases higher : z.2=y
    · exact hx (by geo58)
    · have same : z.2=y-1 := by geo58
      by_cases atX : z.1=x
      · exact off (sameFile52 offQ.symm atX.symm (by rcases sg with rfl|rfl <;> geo58))
      · have jaz : z=(x+2*s,y-1) := by rcases sg with rfl|rfl <;> geo58
        subst z
        have zz : Attacked (x+s,y+1) (x,y+1) (x+2*s,y-1) := by
          refine ⟨(s,-1),?_,2,by decide,by geo58,?_⟩
          · rcases sg with rfl|rfl <;> decide
          · intro j a h wed
            rcases sg with rfl|rfl <;> geo58
        exact off zz

/-- At the real South edge with King support two rows away,
all three consecutive squares of the rim (the checked square
and its neighbors) must be on Queen rays. Off the rim itself,
the only possible final placement is directly one row above
Black. This supplies a geometry test after scalar work has
fallen to zero. It does not presuppose a Queen move count. -/
theorem lastSouthRay58 {n : ℕ} {x u : ℤ} {Q : P45}
    (west : OnBoard n (x-1,0)) (east : OnBoard n (x+1,0))
    (onQ : OnBoard n Q) (check : Attacked (u,2) Q (x,0))
    (empty : ¬∃ f, BMove n (u,2) Q (x,0) f) :
    Q.2=0 ∨ Q=(x,1) := by
  have touch (s : ℤ) (sign : s= -1 ∨ s=1) (on : OnBoard n (x+s,0)) :
      DefenseLine Q (x+s,0) := by
    by_contra! off
    have reply : BMove n (u,2) Q (x,0) (x+s,0) := by
      exact ⟨on,by rcases sign with rfl|rfl <;> geo58,by geo58,by geo58,
        Or.inr (centre_not_attacked off)⟩
    exact empty ⟨_,reply⟩
  have mid : DefenseLine Q (x,0) := by
    by_contra! off
    exact centre_not_attacked off check
  have a : DefenseLine Q (x-1,0) := by simpa [sub_eq_add_neg] using touch (-1) (Or.inl rfl) (by simpa [sub_eq_add_neg] using west)
  have b := touch 1 (Or.inr rfl) east
  geo58

#print axioms eastNotRetired58
#print axioms paidThenFree58
#print axioms lastSouthRay58
end OMA.S_oeis_a225551.SolLower58

