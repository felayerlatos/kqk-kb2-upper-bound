import FringeKernel
import Mirror
namespace OMA.S_oeis_a225551.CornerFringe
open TimedHandoff StraightTurn
open EdgeBridge (tr After)
theorem declared (row : ℕ → Node) (N : ℕ) (cert : ∀ i<N, leafOK row N i=true)
    {n : ℕ} (k i : ℕ) (bound : i<N) (fuel : (row i).d≤k) (room : fits n (row i)) :
    WMove n (row i).w (row i).q (row i).b (row i).W (row i).Q ∧
      After n (k-1) (row i).W (row i).Q (row i).b := by
  have h := cert i bound
  simp only [leafOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,legal⟩,guard⟩,live⟩,all⟩ := h
  have fit : Fits n 0 (frame (row i)) := by
    simp [fits] at room
    simp [Fits,frame];omega
  have zero (p : Pt) : tr 0 p=p := by simp [tr]
  refine ⟨by simpa only [zero] using white_of fit legal,?_,?_⟩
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
    exact ⟨by simpa using nonq,by rw [← hw,← hq,← hb];exact bottom row N cert (k-1) j hj (by omega) (by unfold fits at *;omega)⟩


theorem rotateAfter {n k : ℕ} {w q b : Pt} (h : After n k w q b) :
    After n k (NarrowHandoff.rot n w) (NarrowHandoff.rot n q) (NarrowHandoff.rot n b) := by
  refine ⟨h.1.imp NarrowHandoff.attack (fun ⟨z,v⟩ => ⟨_,NarrowHandoff.black v⟩),?_⟩
  intro z hz
  obtain ⟨nc,W⟩ := h.2 (NarrowHandoff.rot n z) (by simpa using NarrowHandoff.black hz)
  exact ⟨fun eq => nc (by simpa using congrArg (NarrowHandoff.rot n) eq),by simpa using NarrowHandoff.rotateWin W⟩
end OMA.S_oeis_a225551.CornerFringe
