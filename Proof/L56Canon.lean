import L56Switch

namespace OMA.S_oeis_a225551.SolLower56
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55
open private sameFile52 from L52Face
open private belowRay55 from L55Counter
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

local macro "geo56" : tactic =>
  `(tactic| (simp [chaseW55,sb52,loc45,Upper56,ClearRank56,excess56,DefenseLine,KAdj,OnBoard,
    Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

private theorem blockFile56 {w q b : P45}
    (file : q.1=b.1) (low : b.2<w.2) (high : w.2<q.2) (wx : w.1=q.1) :
    ¬Attacked w q b := by
  intro att
  obtain ⟨d,hd,k,lo,e,noc⟩ := att
  have z : d=(0,-1) := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with t|t|t|t|t|t|t|t <;> rw [t] at e ⊢ <;> simp [Prod.ext_iff] at e ⊢ <;> omega
  rw [z] at e noc
  let i := (q.2-w.2).toNat
  have len : (i:ℤ)=q.2-w.2 := by dsimp [i];omega
  have ey : (k:ℤ)=q.2-b.2 := by simp [Prod.ext_iff] at e;omega
  exact noc i (by omega) (by omega) (by simp [Prod.ext_iff,wx,len])

theorem oneSwitch56 {n g : ℕ} {L k : ℤ} {U : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (diff : U≠chaseW55 L g)
    (m : WMove n (chaseW55 L g) (sb52 L g (0,3)) (sb52 L g (-1,0)) U (sb52 L g (0,3))) :
    BMove n U (sb52 L g (0,3)) (sb52 L g (-1,0)) (sb52 L g (-2,0)) ∧
    excess56 n .east (k-1) (sb52 L g (-2,0))=excess56 n .east k (sb52 L g (-1,0))-2 ∧
    excess56 n .south (k-1) (sb52 L g (-2,0))=excess56 n .south k (sb52 L g (-1,0))-1 := by
  have hi := switchRank56 (by geo56 : Upper56 L g (chaseW55 L g)) diff m
  exact ⟨⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩,by geo56,by geo56⟩

/-- The southeast switch steps in front of its own queen and opens
the old file. This is the only first King move doing so here. -/
theorem oneLineOpen56 {n g : ℕ} {L h : ℤ} {U : P45}
    (lo : 0≤h) (hi : h≤1) (diff : U≠chaseW55 L g)
    (m : WMove n (chaseW55 L g) (sb52 L g (0,3)) (sb52 L g (-1,0)) U (sb52 L g (0,3))) :
    Attacked U (sb52 L g (0,3)) (sb52 L g (0,h)) ↔ U≠sb52 L g (0,2) := by
  have air := switchRank56 (by geo56 : Upper56 L g (chaseW55 L g)) diff m
  have occ : U≠sb52 L g (0,3) := by
    rcases m with a|a
    · exact a.2.2.2.1
    · exact (diff a.1).elim
  constructor
  · intro a eq
    subst U
    exact blockFile56 (by geo56) (by geo56) (by geo56) (by geo56) a
  · intro non
    by_cases row : U.1=(sb52 L g (0,3)).1
    · have top : (sb52 L g (0,3)).2<U.2 := by geo56
      exact belowRay55 (by geo56) (by geo56) top
    · exact sameFile52 (by geo56) (by geo56) (Ne.symm row)

theorem twoLineStays56 {n g : ℕ} {L h : ℤ} {U : P45}
    (lo : 0≤h) (hi : h≤1) (diff : U≠chaseW55 L g)
    (m : WMove n (chaseW55 L g) (sb52 L g (-1,2)) (sb52 L g (-2,0)) U (sb52 L g (-1,2))) :
    Attacked U (sb52 L g (-1,2)) (sb52 L g (-1,h)) := by
  have air := switchRank56 (by geo56 : Upper56 L g (chaseW55 L g)) diff m
  have occ : U≠sb52 L g (-1,2) := by
    rcases m with a|a
    · exact a.2.2.2.1
    · exact (diff a.1).elim
  by_cases row : U.1=(sb52 L g (-1,2)).1
  · have top : (sb52 L g (-1,2)).2<U.2 := by geo56
    exact belowRay55 (by geo56) (by geo56) top
  · exact sameFile52 (by geo56) (by geo56) (Ne.symm row)

/-- Geometric obstruction after the second ordinary West seat. -/
theorem twoSwitchNorth56 {n g : ℕ} {L k : ℤ} {U : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (diff : U≠chaseW55 L g) (no : U≠sb52 L g (-2,2))
    (m : WMove n (chaseW55 L g) (sb52 L g (-1,2)) (sb52 L g (-2,0)) U (sb52 L g (-1,2))) :
    BMove n U (sb52 L g (-1,2)) (sb52 L g (-2,0)) (sb52 L g (-3,1)) ∧
    excess56 n .east (k-1) (sb52 L g (-3,1))=excess56 n .east k (sb52 L g (-2,0))-2 ∧
    excess56 n .south (k-1) (sb52 L g (-3,1))=excess56 n .south k (sb52 L g (-2,0))-2 := by
  have hop := (kingAhead53 m diff).2.1
  exact ⟨⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩,by geo56,by geo56⟩

private theorem diagShot56 (L : ℤ) (g : ℕ) :
    Attacked (sb52 L g (-2,2)) (sb52 L g (-1,2)) (sb52 L g (-3,0)) := by
  refine ⟨(-1,-1),by decide,2,by decide,by geo56,?_⟩
  intro i lo hi eq
  geo56

theorem twoCentralReplies56 {n g : ℕ} {L : ℤ} {f : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) :
    BMove n (sb52 L g (-2,2)) (sb52 L g (-1,2)) (sb52 L g (-2,0)) f ↔
    f=sb52 L g (-3,-1) ∨ f=sb52 L g (-2,-1) := by
  constructor
  · intro r
    have hop := r.2.1
    have sep := r.2.2.2.1
    have ne : f≠sb52 L g (-1,2) := by geo56
    have off := r.2.2.2.2.resolve_left ne
    have left : f.1≠(sb52 L g (-1,0)).1 := by
      intro e
      exact off (sameFile52 ne.symm (by geo56) (by geo56))
    have no : f≠sb52 L g (-3,0) := by intro e;rw [e] at off;exact off (diagShot56 L g)
    have noY : f.2≠(sb52 L g (0,1)).2 := by
      intro e
      exact sep (by geo56)
    geo56
  · intro h
    rcases h with r|r <;> subst f <;>
      exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩

#print axioms oneSwitch56
#print axioms oneLineOpen56
#print axioms twoLineStays56
#print axioms twoSwitchNorth56
#print axioms twoCentralReplies56
end OMA.S_oeis_a225551.SolLower56

