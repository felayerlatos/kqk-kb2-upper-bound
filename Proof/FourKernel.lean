import Kernel
namespace OMA.S_oeis_a225551.AlignedHandoff.Four
open StraightTurn TimedHandoff
open EdgeBridge (tr)
def frame : Window := ⟨0,16,16,true⟩
def leafOK (row : ℕ → Leaf) (N i : ℕ) : Bool :=
  let s := row i
  let zs := allowed frame s.W s.Q s.b
  decide (0 < s.d) && whiteOK frame s.w s.q s.b s.W s.Q && guarded frame s.b &&
    (EdgeBridge.atk s.W s.Q s.b || !zs.isEmpty) && zs.all fun z => decide (z≠s.Q) &&
      s.kids.any fun j => let t := row j
                          decide (j < N ∧ t.w=s.W ∧ t.q=s.Q ∧ t.b=z ∧ t.d < s.d)
theorem bottom (row : ℕ → Leaf) (N : ℕ) (cert : ∀ i < N, leafOK row N i=true)
    {n a} (fit : Fits n a frame) (k i : ℕ) (bound : i < N) (fuel : (row i).d ≤ k) :
    Win n k (tr a (row i).w) (tr a (row i).q) (tr a (row i).b) := by
  induction k generalizing i with
  | zero =>
    have h := cert i bound
    simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have := h.1.1.1.1;omega
  | succ k ih =>
    have h := cert i bound
    simp only [leafOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_,legal⟩,guard⟩,live⟩,all⟩ := h
    refine ⟨_,_,white_of fit legal,?_,?_⟩
    · rcases live with hit|alive
      · exact Or.inl (EdgeBridge.atk_ok.mp hit)
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using alive :
          allowed frame (row i).W (row i).Q (row i).b ≠ [])
        exact Or.inr ⟨tr a z,(replies_iff fit guard).1 hz⟩
    · intro dest move
      obtain ⟨z,rfl⟩ := EdgeBridge.unshift a dest
      obtain ⟨nonq,found⟩ := all z ((replies_iff fit guard).2 move)
      rw [List.any_eq_true] at found
      obtain ⟨j,_,ok⟩ := found
      simp only [decide_eq_true_eq] at ok
      obtain ⟨hj,hw,hq,hb,cost⟩ := ok
      exact ⟨by simpa using nonq,by rw [← hw,← hq,← hb];exact ih j hj (by omega)⟩

end OMA.S_oeis_a225551.AlignedHandoff.Four
