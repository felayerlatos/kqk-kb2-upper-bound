import L54Boundary

namespace OMA.S_oeis_a225551.SolLower54
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53
open private sealSouth52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

local macro "geo54" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

/-- Use the White approach clock rather than the particular
relative rank three. At one less remaining turn, even a King
on relative rank two is already on the South quota. -/
theorem relayQuota54 {n g k : ℕ} {L h : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1)
    (east : (k:ℤ)≤L-(g:ℤ)-3) (quota : (k:ℤ)+1≤sideDist42 n .south w)
    (clr : RailClear54 L g q) (hc : HighClear54 L g q)
    (st : Start n w q (sb52 L g (0,h))) :
    ¬Win n k w q (sb52 L g (0,h)) := by
  by_cases deep : (k:ℤ)≤L-(g:ℤ)-5+h
  · exact railDepthDone54 bd wide h0 h1 deep st
  by_cases top : (k:ℤ)=L-(g:ℤ)-3
  · exact relayHigh54 bd wide h0 h1 east (by geo54) hc st
  have hh : h=0 := by omega
  subst h
  have k4 : (k:ℤ)=L-(g:ℤ)-4 := by omega
  have nn : 2≤n := by omega
  have only : SoleSouth52 n k w q (sb52 L g (0,0)) := by
    intro a can
    have d := can.1.1
    cases a with
    | south => rfl
    | east | west | north => exfalso;geo54
  by_cases lt : (k:ℤ)+1<sideDist42 n .south w
  · exact sealSouth52 nn st only (Or.inr lt)
  let j := k-1
  have kj : k=j+1 := by dsimp [j];omega
  have dj : (j:ℤ)=L-(g:ℤ)-5 := by dsimp [j];omega
  have eq : sideDist42 n .south w=(j:ℤ)+2 := by omega
  rw [kj] at only ⊢
  apply tightSouth53 nn st only eq (by simp [Edge,sb52,loc45];omega)
  intro U m d
  obtain ⟨_,_,_,sep⟩ := kingAhead53 m (by intro e;rw [e] at d;omega)
  have r : BMove n U q (sb52 L g (0,0)) (sb52 L g (0,1)) :=
    ⟨by geo54,by geo54,by geo54,by geo54,Or.inr (centre_not_attacked clr.2)⟩
  exact southCut53 nn st only m r (Or.inl (by geo54))

/-- A directly usable response rule on any legal White move.
The Black reply is not chosen separately for the two faces. -/
theorem neutralFinishes54 {n g k : ℕ} {L h : ℤ} {w q U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1)
    (st : Start n w q (sb52 L g (0,h))) (m : WMove n w q (sb52 L g (0,h)) U Q)
    (guard : RailGuard54 L g U) (clr : RailClear54 L g Q) (hc : HighClear54 L g Q)
    (east : (k:ℤ)≤L-(g:ℤ)-3)
    (south : (k:ℤ)≤L-(g:ℤ)-5+(1-h) ∨ (k:ℤ)+1≤sideDist42 n .south U) :
    BMove n U Q (sb52 L g (0,h)) (sb52 L g (0,1-h)) ∧
    ¬Win n k U Q (sb52 L g (0,1-h)) := by
  obtain ⟨r,nc⟩ := neutralRail54 bd wide h0 h1 clr guard
  have new := stepStart st m r nc
  refine ⟨r,?_⟩
  exact south.elim
    (fun deeper=>railDepthDone54 bd wide (by omega) (by omega) deeper new)
    (fun q=>relayQuota54 bd wide (by omega) (by omega) east q clr hc new)

#print axioms relayQuota54
#print axioms neutralFinishes54
end OMA.S_oeis_a225551.SolLower54
