import Relative
namespace OMA.S_oeis_a225551.AlignedHandoff
theorem far_file {c r t : ℕ} {l q d : ℤ} (p : Relative c r t l q d) (far : 1 < l) :
    q-l=t := by
  induction p with
  | start => omega
  | @move t l q d L Q D prev live adj cell file ih =>
    unfold Step at adj;simp only [abs_le] at adj
    split_ifs at file with more
    · have h := ih more;omega
    · omega

theorem aligned_only_two {c r t : ℕ} {l q d : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (p : Relative c r t l q d) (l0 : l=0) (q2 : q=2) (d1 : d=1) : t=2 := by
  cases p with
  | start => omega
  | @move t a b e L Q D prev live adj cell file =>
    have inv := invariants hc hr prev
    unfold Step at adj;unfold Inside at inv
    simp only [abs_le] at adj
    split_ifs at file with far
    · have := far_file prev far;omega
    · omega

theorem actually_aligned_two {c r : ℕ} (hc : 3 ≤ c) (bounds : c ≤ r ∧ r ≤ c+1) :
    Relative c r 2 0 2 1 := by
  have first : Relative c r 1 2 3 1 := Relative.move Relative.start
    (by simp) (by unfold Step;decide) (by unfold Inside;omega) (by decide)
  exact Relative.move first (by simp) (by unfold Step;decide) (by unfold Inside;omega) (by decide)

theorem time_classes {c r t : ℕ} {l q d : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (height : r ≤ c+1) (p : Relative c r t l q d) (ready : |l| ≤ 1)
    (early : (c:ℤ)+2-r ≤ t) (late : (c:ℤ)+2-r < t → q=(t:ℤ)+l ∧ 0 ≤ l) :
    (l= -1 ∨ l=0 ∨ l=1) ∧ 1 ≤ d ∧ d ≤ min (r:ℤ) ((t:ℤ)+1) ∧
    (q=2 → d≠2) ∧ ((c:ℤ)+2-r < t → l=0 ∨ l=1) ∧
    (q=2 → (c:ℤ)+2-r < t → r=c+1 ∧ t=2 ∧ l=0) ∧
    (l=0 → q=2 → d=1 → t=2 ∧ (r=c ∨ r=c+1)) := by
  have inv := invariants hc hr p
  unfold Inside at inv;rw [abs_le] at ready
  have focused := aligned_only_two hc hr p
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · intro z;have := late z;omega
  · intro q2 z;have := late z;omega
  · intro eq q2 d1;have := focused eq q2 d1;omega
theorem arrival_exact {n c r : ℕ} (hc : 3 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+3 < n) (l d m delay : ℤ) :
    Arrival c r l d m delay ↔ ∃ (t : ℕ) (q : ℤ),
      TimedHandoff.Chase n c r t ((c:ℤ)-q+l,(r:ℤ)+1) ((c:ℤ)-q,(r:ℤ)-d) ∧ |l| ≤ 1 ∧
      delay=(t:ℤ)-((c:ℤ)+2-r) ∧ m=(if q=2 then 3 else 2) := by
  constructor
  · rintro ⟨t,q,rel,lag,pos,dt,off⟩
    have path := relative_chase hc hr height room rel
    rw [show high c r t=(r:ℤ)+1 by unfold high;omega] at path
    exact ⟨t,q,path,lag,dt,off⟩
  · rintro ⟨t,q,path,lag,dt,off⟩
    obtain ⟨h,p⟩ := chase_relative hc hr height room path
    exact ⟨t,q,by simpa using p,lag,by dsimp [high] at h;omega,dt,off⟩
#print axioms arrival_exact
#print axioms aligned_only_two
end OMA.S_oeis_a225551.AlignedHandoff
