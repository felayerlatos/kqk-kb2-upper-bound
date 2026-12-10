import L57Clock

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
open private sameFile52 from L52Face
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

local macro "geo57" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

/-- Both Black replies to the short paid queen switch. -/
theorem shortFirst57 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) :
    let W := sb52 L g (-2,2)
    let Q := sb52 L g (-2,1)
    let B := sb52 L g (-2,0)
    WMove n W (sb52 L g (-1,2)) B W Q ∧
    ∀ f, BMove n W Q B f ↔ ∃ s : ℤ, (s= -1 ∨ s=1) ∧ f=sb52 L g (-2+s,-1) := by
  dsimp only
  have trap : RepeatTrap56 (-2) (-2,1) := Or.inl rfl
  obtain ⟨m,_⟩ := tripleActual56 bd wide (by omega) (by omega) trap
  refine ⟨m,fun f=>⟨?_,?_⟩⟩
  · intro rep
    have a := (protectedTriple56 bd wide (by omega) (by omega) m).2 (by
      have e : coord53 L g (sb52 L g (-2,1))=(-2,1) := by simp [coord53];geo57
      rw [e]; exact trap) f rep
    have hop := rep.2.1
    have rank : f.2=(sb52 L g (-2,-1)).2 := by geo57
    have file : f.1≠(sb52 L g (-2,1)).1 := by
      intro ef
      have ne : f≠sb52 L g (-2,1) := by geo57
      have hit : Attacked (sb52 L g (-2,2)) (sb52 L g (-2,1)) f := by
        refine ⟨(0,-1),by decide,2,by decide,by geo57,?_⟩
        intro i lo hi e
        geo57
      exact rep.2.2.2.2.resolve_left ne hit
    have t : f=sb52 L g (-3,-1) ∨ f=sb52 L g (-1,-1) := by geo57
    rcases t with e|e
    · exact ⟨-1,Or.inl rfl,e⟩
    · exact ⟨1,Or.inr rfl,e⟩
  · rintro ⟨s,hs,rfl⟩
    rcases hs with rfl|rfl <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩

/-- Resolve the first King switch without assuming which of the
two black answers was selected. Both replies to it now lose a
rank, with an immutable queen and a King that went South. -/
theorem shortKing57 {n g : ℕ} {L s : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) (side : s= -1 ∨ s=1) :
    let W := sb52 L g (-2,2)
    let U := sb52 L g (-2+s,1)
    let Q := sb52 L g (-2,1)
    let B := sb52 L g (-2+s,-1)
    WMove n W Q B U Q ∧
    ∀ f, BMove n U Q B f ↔ f=sb52 L g (-2+s,-2) ∨ f=sb52 L g (-2+2*s,-2) := by
  dsimp only
  have wm : WMove n (sb52 L g (-2,2)) (sb52 L g (-2,1)) (sb52 L g (-2+s,-1))
      (sb52 L g (-2+s,1)) (sb52 L g (-2,1)) := by
    rcases side with rfl|rfl <;>
      exact Or.inl ⟨rfl,by geo57,by geo57,by geo57,by geo57,by geo57⟩
  refine ⟨wm,fun f=>⟨?_,?_⟩⟩
  · intro r
    have hop := r.2.1
    have sep := r.2.2.2.1
    have no0 : f.2≠(sb52 L g (-2,0)).2 := by
      intro y
      exact sep (by geo57)
    have nc : f≠sb52 L g (-2,1) := by geo57
    have off := r.2.2.2.2.resolve_left nc
    have file : f.1≠(sb52 L g (-2,1)).1 := by
      intro ef
      exact off (sameFile52 nc.symm ef.symm (by geo57))
    have no1 : f.2≠(sb52 L g (-2,-1)).2 := by
      intro y
      have t : f=sb52 L g (-2+2*s,-1) := by
        have ne := hop.2
        rcases side with rfl|rfl <;> geo57
      subst f
      have h : Attacked (sb52 L g (-2+s,1)) (sb52 L g (-2,1)) (sb52 L g (-2+2*s,-1)) := by
        refine ⟨(s,-1),?_,2,by decide,by geo57,?_⟩
        · rcases side with rfl|rfl <;> decide
        · intro i lo hi e
          rcases side with rfl|rfl <;> geo57
      exact off h
    rcases side with rfl|rfl <;> geo57
  · rintro (rfl|rfl) <;> rcases side with rfl|rfl <;>
      exact ⟨by geo57,by geo57,by geo57,by geo57,Or.inr (centre_not_attacked (by geo57))⟩

theorem firstUnpaid57 {n g : ℕ} {L s k : ℤ} {f : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) (side : s= -1 ∨ s=1)
    (rep : BMove n (sb52 L g (-2+s,1)) (sb52 L g (-2,1)) (sb52 L g (-2+s,-1)) f) :
    south57 n (k-1) f=south57 n k (sb52 L g (-2+s,-1)) ∧
    escort57 n (k-1) (sb52 L g (-2+s,1))=escort57 n k (sb52 L g (-2,2)) ∧
    (east57 n (k-1) f=east57 n k (sb52 L g (-2+s,-1))-1 ∨
      east57 n (k-1) f=east57 n k (sb52 L g (-2+s,-1))+s-1) := by
  obtain ⟨_,all⟩ := shortKing57 bd wide side
  rcases (all f).1 rep with rfl|rfl <;> simp [south57,escort57,east57] <;> geo57

#print axioms shortFirst57
#print axioms shortKing57
#print axioms firstUnpaid57
end OMA.S_oeis_a225551.SolLower57

