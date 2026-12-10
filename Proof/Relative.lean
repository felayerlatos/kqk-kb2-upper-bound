import Reach
namespace OMA.S_oeis_a225551.AlignedHandoff
open StraightTurn TimedHandoff

def high (c r t : ℕ) : ℤ := max ((r:ℤ)+1) ((c:ℤ)+3-t)
def Inside (c r : ℕ) (q d : ℤ) := 1 ≤ q ∧ q ≤ c ∧ 1 ≤ d ∧ d ≤ r ∧ q≠d
def Step (q d Q D : ℤ) := |Q-q| ≤ 1 ∧ |D-d| ≤ 1 ∧ (Q≠q ∨ D≠d)
/-- q=c-x, d=r-y and l=i-x. The two unit increments are the actual black step. -/
inductive Relative (c r : ℕ) : ℕ → ℤ → ℤ → ℤ → Prop where
  | start : Relative c r 0 2 2 1
  | move {t : ℕ} {l q d L Q D : ℤ} :
    Relative c r t l q d → ¬(|l| ≤ 1 ∧ (c:ℤ)+2-r ≤ t) →
    Step q d Q D → Inside c r Q D →
    L=(if 1 < l then l-1 else 0)+(Q-q) → Relative c r (t+1) L Q D

theorem invariants {c r t : ℕ} {l q d : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (p : Relative c r t l q d) :
    Inside c r q d ∧ -1 ≤ l ∧ 0 ≤ (c:ℤ)-q+l ∧ (c:ℤ)-q+l ≤ c ∧ q ≤ t+2 ∧ d ≤ t+1 := by
  induction p with
  | start => unfold Inside;omega
  | @move t l q d L Q D prev guard adj cell file ih =>
    unfold Step at adj;unfold Inside at *
    simp only [abs_le] at adj
    split_ifs at file <;> omega

theorem relative_chase {n c r t : ℕ} {l q d : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (bound : r ≤ c+1) (room : c+3 < n) (p : Relative c r t l q d) :
    Chase n c r t ((c:ℤ)-q+l,high c r t) ((c:ℤ)-q,(r:ℤ)-d) := by
  induction p with
  | start =>
    convert (Chase.start (n:=n) (c:=c) (r:=r)) using 1 <;> simp [high,Prod.ext_iff] <;> omega
  | @move t l q d L Q D prev live adj cell file ih =>
    have inv := invariants hc hr prev
    have cur : Cell c r ((c:ℤ)-q) ((r:ℤ)-d) := by unfold Cell;unfold Inside at inv;omega
    have next : Cell c r ((c:ℤ)-Q) ((r:ℤ)-D) := by unfold Cell;unfold Inside at cell;omega
    have leg : KAdj ((c:ℤ)-q,(r:ℤ)-d) ((c:ℤ)-Q,(r:ℤ)-D) := by
      unfold Step at adj;rw [abs_le,abs_le] at adj
      refine ⟨?_,?_,?_⟩
      · intro e;have ex := congrArg Prod.fst e;have ey := congrArg Prod.snd e;dsimp at ex ey;omega
      · dsimp;rw [abs_le];omega
      · dsimp;rw [abs_le];omega
    have H : high c r (t+1)=max ((r:ℤ)+1) (high c r t-1) := by unfold high;omega
    have I : (c:ℤ)-Q+L=(if (c:ℤ)-q+1 < (c:ℤ)-q+l then (c:ℤ)-q+l-1 else (c:ℤ)-q) := by
      split_ifs at * <;> omega
    have guard : ¬(|((c:ℤ)-q+l)-((c:ℤ)-q)| ≤ 1 ∧ high c r t=(r:ℤ)+1) := by
      simp only [high,abs_le] at *;omega
    apply Chase.step ih guard I H
    · left
      have ii : 0 ≤ (c:ℤ)-Q+L ∧ (c:ℤ)-Q+L ≤ c ∧ |((c:ℤ)-Q+L)-((c:ℤ)-q+l)| ≤ 1 := by
        unfold Inside at inv;split_ifs at I <;> simp only [abs_le] <;> omega
      have moved : ((c:ℤ)-q+l,high c r t)≠((c:ℤ)-Q+L,high c r (t+1)) := by
        intro eq
        have ex := congrArg Prod.fst eq
        have ey := congrArg Prod.snd eq
        dsimp only at ex ey
        rw [H] at ey
        simp only [abs_le] at guard
        split_ifs at I <;> omega
      refine ⟨rfl,by simp [OnBoard,high];omega,⟨moved,by rw [abs_sub_comm];exact ii.2.2,
        by simp [high,abs_le];omega⟩,by simp [Prod.ext_iff,high];omega,
        by simp [Prod.ext_iff,high];unfold Inside at inv;omega,
        by simp [KAdj,Prod.ext_iff,high,abs_le];unfold Inside at inv;omega⟩
    · apply (cage_move (by omega) (by omega) (by unfold high;omega) cur).2
      exact ⟨leg,next⟩

theorem chase_relative {n c r t : ℕ} {w b : ℤ × ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (bound : r ≤ c+1) (room : c+3 < n) (p : Chase n c r t w b) :
    w.2=high c r t ∧ Relative c r t (w.1-b.1) ((c:ℤ)-b.1) ((r:ℤ)-b.2) := by
  induction p with
  | start => exact ⟨by simp [high];omega,by simpa using (Relative.start (c:=c) (r:=r))⟩
  | @step t i h x y I H f g prev guard wi wh wm bm ih =>
    obtain ⟨old,rel⟩ := ih
    have inv := invariants hc hr rel
    have cell : Cell c r x y := by unfold Cell;unfold Inside at inv;dsimp at inv;omega
    have high2 : (r:ℤ) < H := by omega
    obtain ⟨st,p2⟩ := (cage_move (by omega) (by omega) high2 cell).1 bm
    refine ⟨by dsimp at old ⊢;unfold high at *;omega,Relative.move rel ?_ ?_ ?_ ?_⟩
    · dsimp at *;simp only [high,abs_le] at *;omega
    · unfold Step;simp [KAdj,Prod.ext_iff,abs_le] at st;simp only [abs_le];dsimp;omega
    · unfold Inside;unfold Cell at p2;dsimp;omega
    · dsimp;split_ifs at * <;> omega

theorem exact_coordinates {n c r t : ℕ} {l q d : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r)
    (bound : r ≤ c+1) (room : c+3 < n) :
    Relative c r t l q d ↔
    Chase n c r t ((c:ℤ)-q+l,high c r t) ((c:ℤ)-q,(r:ℤ)-d) := by
  refine ⟨relative_chase hc hr bound room,?_⟩
  intro h
  simpa using (chase_relative hc hr bound room h).2

/-- Four coordinates of an actual first arrival: lag, rank gap, prescribed
queen offset and time after vertical arrival. q is forgotten only at the end. -/
def Arrival (c r : ℕ) (l d m delay : ℤ) := ∃ (t : ℕ) (q : ℤ),
  Relative c r t l q d ∧ |l| ≤ 1 ∧ 0 ≤ delay ∧ delay=(t:ℤ)-((c:ℤ)+2-r) ∧
    m=(if q=2 then 3 else 2)
#print axioms exact_coordinates
end OMA.S_oeis_a225551.AlignedHandoff
