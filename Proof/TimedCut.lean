import Relative
namespace OMA.S_oeis_a225551.AlignedHandoff
open StraightTurn KnightRun TimedHandoff
/-- For the prescribed fixed-queen chase, supply only actually affordable
    terminal contracts. Arrivals later than the vertical minimum have a short file. -/
theorem reachable_timed {n c r : ℕ} (hc : 3 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  suffices run : ∀ (k t : ℕ) (i h x y : ℤ), t+k=c-1 →
      (0 ≤ i ∧ i < n) → ((r:ℤ)+1 ≤ h ∧ h < n) → Cell c r x y →
      h=max ((r:ℤ)+1) ((c:ℤ)+3-t) → x ≤ i+1 → (x+1 < i → i=(c:ℤ)-t) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ x ≤ i) →
      Chase n c r t (i,h) (x,y) → Win n (2*c+r-t) (i,h) (c,r) (x,y) by
    simpa using run (c-1) 0 c ((c:ℤ)+3) ((c:ℤ)-2) ((r:ℤ)-1) (by omega)
      (by omega) (by omega) (by unfold Cell;omega) (by omega) (by omega) (by simp) (by omega) Chase.start
  intro k
  induction k with
  | zero =>
    intro t i h x y clock wi wh p ht ahead trail late actual
    have cp := p; unfold Cell at cp
    have flat : h=(r:ℤ)+1 := by omega
    rw [flat]
    have lag : |i-x| ≤ 1 := by rw [abs_le];by_contra bad;have := trail (by omega);omega
    exact finish t i x y (by omega) (by omega) wi.1 wi.2 lag p (chase_relative hc hr height (by omega) actual).2
      (by intro z;have := late z;rw [abs_le] at lag;omega)
  | succ k ih =>
    intro t i h x y clock wi wh p ht ahead trail late actual
    by_cases ready : |i-x| ≤ 1 ∧ h=(r:ℤ)+1
    · obtain ⟨lag,rfl⟩ := ready
      exact finish t i x y (by omega) (by omega) wi.1 wi.2 lag p (chase_relative hc hr height (by omega) actual).2
        (by intro z;have := late z;rw [abs_le] at lag;omega)
    let I := if x+1 < i then i-1 else x
    let H := max ((r:ℤ)+1) (h-1)
    have cp := p
    unfold Cell at cp
    have vertical : h-((r:ℤ)+1) ≤ k+1 := by omega
    have ii : 0 ≤ I ∧ I < n ∧ |I-i| ≤ 1 := by
      by_cases far : x+1 < i <;> simp [I,far,abs_le] <;> omega
    have hh : (r:ℤ)+1 ≤ H ∧ H < n ∧ |H-h| ≤ 1 ∧ H-((r:ℤ)+1) ≤ k := by simp only [H,abs_le];omega
    have moved : (i,h)≠(I,H) := by
      by_cases far : x+1 < i <;> simp [Prod.ext_iff,I,far,H] <;> simp only [abs_le] at ready <;> omega
    have leg : WMove n (i,h) (c,r) (x,y) (I,H) (c,r) := by
      left;refine ⟨rfl,by simp [OnBoard];omega,?_,by simp [Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
      exact ⟨moved,by rw [abs_sub_comm];exact ii.2.2,by rw [abs_sub_comm];exact hh.2.2.1⟩
    have spec := fun f g => @cage_move n c r I H x y f g (by omega) (by omega) (by omega) p
    obtain ⟨f,g,lg⟩ := cage_live (by omega) (by omega) p
    have clock' : (t:ℤ)+1+k = (c:ℤ)-1 := by omega
    rw [show 2*c+r-t = (2*c+r-(t+1))+1 by omega]
    refine ⟨_,_,leg,Or.inr ⟨(f,g),(spec f g).2 lg⟩,?_⟩
    rintro ⟨a,b⟩ bm
    obtain ⟨adj,next⟩ := (spec a b).1 bm
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    refine ⟨by unfold Cell at next;simp [Prod.ext_iff];omega,
      ih (t+1) I H a b (by omega) ⟨ii.1,ii.2.1⟩ ⟨hh.1,hh.2.1⟩ next ?_ ?_ ?_ ?_ (Chase.step actual ready rfl rfl leg bm)⟩
    · dsimp [H];omega
    · dsimp [I];split_ifs <;> omega
    · dsimp [I];split_ifs <;> omega
    · intro late'
      have flat : h=(r:ℤ)+1 := by omega
      have far : x+1 < i := by simp only [abs_le] at ready;omega
      dsimp [I];rw [if_pos far];have := trail far;omega

#print axioms reachable_timed
end OMA.S_oeis_a225551.AlignedHandoff
