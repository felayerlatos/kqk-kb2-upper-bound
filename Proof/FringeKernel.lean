import Kernel
namespace OMA.S_oeis_a225551.CornerFringe
open StraightTurn TimedHandoff
open EdgeBridge (tr)
structure Node extends Leaf where
  south : ℕ
  west : ℕ
  deriving Inhabited
def frame (s : Node) : Window := ⟨0,s.south,s.west,true⟩
def fits (n : ℕ) (s : Node) := s.south<n ∧ s.west<n
def leafOK (row : ℕ → Node) (N i : ℕ) : Bool :=
  let s := row i
  let box := frame s
  let zs := allowed box s.W s.Q s.b
  decide (0 < s.d) && whiteOK box s.w s.q s.b s.W s.Q && guarded box s.b &&
    (EdgeBridge.atk s.W s.Q s.b || !zs.isEmpty) && zs.all fun z => decide (z≠s.Q) &&
      s.kids.any fun j => let t := row j
                          decide (j < N ∧ t.w=s.W ∧ t.q=s.Q ∧ t.b=z ∧ t.d < s.d ∧ t.south ≤ s.south ∧ t.west ≤ s.west)
theorem bottom (row : ℕ → Node) (N : ℕ) (cert : ∀ i < N, leafOK row N i=true)
    {n : ℕ} (k i : ℕ) (bound : i < N) (fuel : (row i).d ≤ k) (room : fits n (row i)) :
    Win n k (row i).w (row i).q (row i).b := by
  induction k generalizing i with
  | zero =>
    have h := cert i bound
    simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have := h.1.1.1.1;omega
  | succ k ih =>
    have h := cert i bound
    simp only [leafOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_,legal⟩,guard⟩,live⟩,all⟩ := h
    have fit : Fits n 0 (frame (row i)) := by
      simp [fits] at room
      simp [Fits,frame];omega
    have zero (p : Pt) : tr 0 p=p := by simp [tr]
    refine ⟨_,_,by simpa only [zero] using white_of fit legal,?_,?_⟩
    · rcases live with hit|alive
      · exact Or.inl (by simpa only [zero] using (EdgeBridge.atk_ok (a:=0)).mp hit)
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using alive :
          allowed (frame (row i)) (row i).W (row i).Q (row i).b ≠ [])
        exact Or.inr ⟨z,by simpa only [zero] using (replies_iff fit guard).1 hz⟩
    · intro dest move
      obtain ⟨nonq,found⟩ := all dest ((replies_iff fit guard).2 (by simpa only [zero] using move))
      rw [List.any_eq_true] at found
      obtain ⟨j,_,ok⟩ := found
      simp only [decide_eq_true_eq] at ok
      obtain ⟨hj,hw,hq,hb,cost,ms,mw⟩ := ok
      exact ⟨by simpa using nonq,by rw [← hw,← hq,← hb];exact ih j hj (by omega) (by unfold fits at *;omega)⟩

end OMA.S_oeis_a225551.CornerFringe
