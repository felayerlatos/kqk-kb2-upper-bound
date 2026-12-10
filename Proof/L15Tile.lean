module
public import L14Rank
public import L14Pair
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower15
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12 SolLower13 SolLower14
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def diag (p : P) : ℤ := p.1+p.2

def RearTile (p : P) : Prop :=
  -1≤p.1 ∧ p.1≤1 ∧ -1≤p.2 ∧ p.2≤1 ∧ diag p≤0

def TilePair (q : P) : Prop :=
  ∃ f a : P, RearTile f ∧ RearTile a ∧ KAdj (0,0) f ∧ KAdj f a ∧ Free q f ∧ Free q a

def LocalAnswer (q : P) : Prop :=
  (KAdj (0,0) q ∧ diag q≤1) ∨ TilePair q

local macro "geo" : tactic =>
  `(tactic| (simp [RearTile,diag,KAdj,abs_le,Prod.ext_iff,Free,DefenseLine,Prod.swap] at * <;> omega))

private theorem rowCase (x : ℤ) (nz : x≠0) : LocalAnswer (x,0) := by
  by_cases near : -1≤x ∧ x≤1
  · exact Or.inl ⟨by geo,by geo⟩
  · by_cases left : x≤-2
    · exact Or.inr ⟨(1,-1),(0,-1),by geo,by geo,by geo,by geo,by geo,by geo⟩
    · exact Or.inr ⟨(-1,-1),(0,-1),by geo,by geo,by geo,by geo,by geo,by geo⟩

private theorem answerSwap {q : P} (h : LocalAnswer q.swap) : LocalAnswer q := by
  rcases h with ⟨adj,low⟩|⟨f,a,rf,ra,adj,touch,ff,fa⟩
  · exact Or.inl ⟨by geo,by geo⟩
  · exact Or.inr ⟨f.swap,a.swap,by geo,by geo,by geo,by geo,by geo,by geo⟩

private theorem onOrigin {q : P} (nz : q≠(0,0)) (h : DefenseLine q (0,0)) :
    LocalAnswer q := by
  obtain ⟨x,y⟩ := q
  change x=0 ∨ y=0 ∨ x-y=0 ∨ x+y=0 at h
  rcases h with rfl|rfl|eq|eq
  · apply answerSwap
    exact rowCase y (by geo)
  · exact rowCase x (by geo)
  · by_cases one : x=(-1)
    · exact Or.inl ⟨by geo,by geo⟩
    · exact Or.inr ⟨(-1,0),(0,-1),by geo,by geo,by geo,by geo,by geo,by geo⟩
  · by_cases near : -1≤x ∧ x≤1
    · exact Or.inl ⟨by geo,by geo⟩
    · exact Or.inr ⟨(-1,-1),(-1,0),by geo,by geo,by geo,by geo,by geo,by geo⟩

/-- Uniform over all relative queen locations. With the old seat
off ray it can itself be a partner; with the old seat on ray only
the four directions through it need attention. Captures one step
toward the front are checked separately by the caller. -/
theorem diagonalTile (q : P) (nz : q≠(0,0)) : LocalAnswer q := by
  by_cases hit : DefenseLine q (0,0)
  · exact onOrigin nz hit
  · right
    by_cases fa : Free q (-1,-1)
    · exact ⟨(-1,-1),(0,0),by geo,by geo,by geo,by geo,fa,hit⟩
    · by_cases fb : Free q (-1,0)
      · exact ⟨(-1,0),(0,0),by geo,by geo,by geo,by geo,fb,hit⟩
      · by_cases fd : Free q (0,-1)
        · exact ⟨(0,-1),(0,0),by geo,by geo,by geo,by geo,fd,hit⟩
        · have lay : q=(-2,-1) ∨ q=(-1,-2) := by geo
          rcases lay with rfl|rfl
          · exact ⟨(-1,1),(0,0),by geo,by geo,by geo,by geo,by geo,hit⟩
          · exact ⟨(1,-1),(0,0),by geo,by geo,by geo,by geo,by geo,hit⟩

#print axioms diagonalTile
end OMA.S_oeis_a225551.SolLower15
