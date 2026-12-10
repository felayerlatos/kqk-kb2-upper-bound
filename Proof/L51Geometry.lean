import L50Solo

namespace OMA.S_oeis_a225551.SolLower51
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem reachLine51 {blk : P45 → Prop} {q V : P45} (h : Reach blk q V) :
    DefenseLine q V := by
  obtain ⟨d,hd,k,kp,eq,_⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at eq <;> simp [DefenseLine] <;> omega

local macro "ray51" : tactic =>
  `(tactic| (simp [KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- In centre-local coordinates, a Queen that remounts from (4,-1)
and covers both northwest seats is on one of three distant points.
This is a full ray intersection, not a bounded search table. -/
theorem westPairRays51 {q : P45} (came : DefenseLine (4,-1) q)
    (a : DefenseLine q (-1,0)) (b : DefenseLine q (-1,1)) :
    q=(-1,-6) ∨ q=(-1,-1) ∨ q=(-1,4) := by
  ray51

def FanSlot51 (p : P45) : Prop :=
  p=(-1,-1) ∨ p=(-1,0) ∨ p=(-1,1) ∨ p=(0,-1) ∨ p=(0,1)

/-- The whole five-slot nonforward fan is never covered by a
distant Queen, even if her new line checks the old seat. -/
theorem freeFive51 {q : P45} (ne : q≠(0,0)) (far : ¬KAdj q (0,0)) :
    ∃ f : P45, FanSlot51 f ∧ ¬DefenseLine q f := by
  by_cases a : ¬DefenseLine q (-1,-1)
  · exact ⟨(-1,-1),Or.inl rfl,a⟩
  by_cases b : ¬DefenseLine q (-1,0)
  · exact ⟨(-1,0),Or.inr (Or.inl rfl),b⟩
  by_cases c : ¬DefenseLine q (-1,1)
  · exact ⟨(-1,1),Or.inr (Or.inr (Or.inl rfl)),c⟩
  by_cases d : ¬DefenseLine q (0,-1)
  · exact ⟨(0,-1),Or.inr (Or.inr (Or.inr (Or.inl rfl))),d⟩
  by_cases e : ¬DefenseLine q (0,1)
  · exact ⟨(0,1),Or.inr (Or.inr (Or.inr (Or.inr rfl))),e⟩
  push Not at a b c d e
  ray51

#print axioms reachLine51
#print axioms westPairRays51
#print axioms freeFive51
end OMA.S_oeis_a225551.SolLower51
