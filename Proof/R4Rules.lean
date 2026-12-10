module
public import SolRules
@[expose] public section

namespace OMA.S_oeis_a225551.SolRim4
open KnightRun Shared
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))
local macro "bk" : tactic =>
  `(tactic| exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩)

/-- Outer support does not mask a queen ray to the enclosed side.
    Prior to the first Black response, the capture source must be ruled
    out separately because the source could be in check. -/
theorem keepLine {n : ℕ} {i h u r x y f g : ℤ}
    (outside : u<i) (inside : 0≤x ∧ x<u) (floor : r+1≤y)
    (source : ¬(x=u-1 ∧ y=r+1))
    (m : BMove n (i,h) (u,r) (x,y) (f,g)) :
    (0≤f ∧ f<u) ∧ r+1≤g ∧ g<n ∧ g≤y+1 ∧ ¬DefenseLine (u,r) (f,g) := by
  obtain ⟨on,st,_,_,noc⟩ := m
  simp [OnBoard] at on
  simp [KAdj,abs_le,Prod.ext_iff] at st
  have ne : (f,g) ≠ (u,r) := by geo
  have off : ¬DefenseLine (u,r) (f,g) := fun l =>
    (noc.resolve_left ne) (defense_attack_box l ne (Or.inl (by dsimp;omega)))
  refine ⟨⟨by omega,?_⟩,?_,by omega,by omega,off⟩ <;>
    simp [DefenseLine] at off <;> omega

theorem lineLive {n : ℕ} {i h u r x y : ℤ} (big : 25≤n)
    (width : 4≤u ∧ u≤5) (outside : u<i) (row : 13≤r ∧ r≤15)
    (inside : 0≤x ∧ x<u) (ys : r+1≤y ∧ y<n) :
    ∃ b, BMove n (i,h) (u,r) (x,y) b := by
  by_cases room : y+1<n
  · by_cases avoid : u-x=y+1-r
    · have x1 : x+1<u := by omega
      exact ⟨(x+1,y+1),by bk⟩
    · exact ⟨(x,y+1),by bk⟩
  · exact ⟨(x,y-1),by bk⟩

#print axioms keepLine
#print axioms lineLive
end OMA.S_oeis_a225551.SolRim4

