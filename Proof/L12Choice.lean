module
public import L12Fork
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false

private theorem bankRay {s : ℕ} {p : P}
    (m : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p)) :
    DefenseLine (4,5) p ∧ p≠(3,6) := by
  rcases m with ⟨_,_,a,_⟩|⟨_,_,notW,_,r⟩
  · exact (a.1 rfl).elim
  · refine ⟨?_,?_⟩
    · obtain ⟨d,hd,k,_,eq,_⟩:=r
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [DefenseLine,tr,Prod.ext_iff] at eq ⊢ <;> omega
    · rintro rfl
      exact notW rfl

/-- If the ordinary branch can only mount the upper pair, the queen
    ray has just these six possible endpoints (when physically on
    board). This is linear geometry, independent of board size. -/
theorem upperOnlySix {s : ℕ} {p : P}
    (m : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p))
    (noLow : ¬∃ k, LowPair p k) (hi : ¬DefenseLine p (0,7)) :
    p=(4,6) ∨ p=(4,10) ∨ p=(4,2) ∨ p=(-1,5) ∨ p=(1,5) ∨ p=(5,6) := by
  have hit : DefenseLine p (0,6) := by
    by_contra no
    exact noLow ⟨6,Or.inr rfl,no,hi⟩
  obtain ⟨ray,blocked⟩:=bankRay m
  have notFile : p.1≠0 := fun eq => hi (Or.inl eq)
  simp [DefenseLine,Prod.ext_iff,notFile] at ray hit blocked ⊢
  omega

theorem firstOldTrapHasLower : LowPair (4,1) 6 := by
  unfold LowPair DefenseLine
  decide

theorem secondOldTrapOnlyHigh : (¬∃ k, LowPair (1,5) k) ∧ ShortWest (1,5) := by
  constructor
  · rintro ⟨k,⟨rfl|rfl,_,_⟩⟩ <;>
      simp [DefenseLine] at *
  · exact ⟨7,Or.inr (Or.inr rfl),by unfold DefenseLine; decide,by unfold DefenseLine; decide⟩

#print axioms upperOnlySix
#print axioms firstOldTrapHasLower
#print axioms secondOldTrapOnlyHigh
end OMA.S_oeis_a225551.SolLower12
