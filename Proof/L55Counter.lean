import L55West

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
open private sameFile52 from L52Face
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

local macro "geo55" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem belowRay55 {w q f : P45} (file : q.1=f.1) (low : f.2<q.2) (above : q.2<w.2) :
    Attacked w q f := by
  let j := (q.2-f.2).toNat
  have len : (j:ℤ)=q.2-f.2 := by dsimp [j];omega
  refine ⟨(0,-1),by decide,j,by omega,?_,?_⟩
  · simp [Prod.ext_iff,file,len]
  · intro i lo hi eq
    have h := congrArg Prod.snd eq
    simp at h
    omega

/-- The alternative file is not an indefinitely reusable static
pair. At this genuine first seal, White can break every vertical
reply on *each* file Black can pick. Only the next black move
is constrained; this is not a mate certificate. -/
theorem breakShiftedPair55 {n g : ℕ} {L : ℤ} {f : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (m : BMove n (sb52 L g (-1,3)) (sb52 L g (0,3)) (sb52 L g (0,0)) f) :
    ∃ Q, WMove n (sb52 L g (-1,3)) (sb52 L g (0,3)) f (sb52 L g (-1,3)) Q ∧
      ∀ b, BMove n (sb52 L g (-1,3)) Q f b → b.1≠f.1 := by
  have hop := m.2.1
  have non : f≠sb52 L g (0,3) := by geo55
  have file : f.1≠(sb52 L g (0,0)).1 := by
    intro eq
    exact (m.2.2.2.2.resolve_left non) (sameFile52 non.symm (by geo55) (by geo55))
  have sides : f.1=(sb52 L g (-1,0)).1 ∨ f.1=(sb52 L g (1,0)).1 := by geo55
  rcases sides with west|east
  · refine ⟨sb52 L g (-1,2),?_,?_⟩
    · right
      refine ⟨rfl,by geo55,by geo55,by geo55,(-1,-1),by decide,1,by decide,by geo55,?_⟩
      intro i lo hi hit
      omega
    intro b rep same
    have h := rep.2.1
    have sep := rep.2.2.2.1
    have low : b.2<(sb52 L g (-1,2)).2 := by
      by_contra! no
      exact sep (by geo55)
    have nc : b≠sb52 L g (-1,2) := by geo55
    exact (rep.2.2.2.2.resolve_left nc) (belowRay55 (by geo55) low (by geo55))
  · refine ⟨sb52 L g (1,4),?_,?_⟩
    · right
      refine ⟨rfl,by geo55,by geo55,by geo55,(1,1),by decide,1,by decide,by geo55,?_⟩
      intro i lo hi hit
      omega
    intro b rep same
    have h := rep.2.1
    have nc : b≠sb52 L g (1,4) := by geo55
    exact (rep.2.2.2.2.resolve_left nc) (sameFile52 nc.symm (by geo55) (by geo55))

theorem touchBoth55 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) :
    let W := sb52 L g (-1,3)
    let U := sb52 L g (0,2)
    let Q := sb52 L g (-1,4)
    let B := sb52 L g (0,0)
    WMove n W Q B U Q ∧
    sideDist42 n .east U+1=sideDist42 n .east W ∧
    sideDist42 n .south U+1=sideDist42 n .south W := by
  dsimp only
  have middle : RailCard54 (L-(g:ℤ)) (-1,4) := Or.inr (Or.inl rfl)
  exact ⟨(earlyKingBreak54 bd (by omega) middle).1,by geo55,by geo55⟩

theorem eastTempo55 (k d : ℤ) :
    (k-1)-(d+1)=(k-d)-2 ∧ (k-1)-d=(k-d)-1 ∧ (k-1)-(d-1)=k-d := by omega

/-- After one first west transfer, the simultaneous diagonal
can be met by a further west step at no South cost. This
retains a South candidate and exhausts the East window only
through r=13, independent of the finite probes. -/
theorem mixedFoot55 {n g k : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (clk : (k:ℤ)=2*(L-(g:ℤ))-14) :
    let W := sb52 L g (0,2)
    let Q := sb52 L g (0,3)
    let B := sb52 L g (-1,0)
    let F := sb52 L g (-2,0)
    BMove n W Q B F ∧
    (Face52 n k W Q F .east ↔ (g:ℤ)+14≤L) ∧ Face52 n k W Q F .south := by
  dsimp only
  refine ⟨⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩,?_,?_⟩
  · unfold Face52
    geo55
  · refine ⟨by geo55,Or.inl ?_⟩
    geo55

#print axioms mixedFoot55

#print axioms breakShiftedPair55
#print axioms touchBoth55
#print axioms eastTempo55
end OMA.S_oeis_a225551.SolLower55
