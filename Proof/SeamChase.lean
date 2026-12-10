import SeamSnap
import SeamWest
namespace OMA.S_oeis_a225551.Seam
open KnightRun StraightTurn Upstream Delayed
set_option maxHeartbeats 1500000
local macro "coord" : tactic => `(tactic| ((try simp [Prod.ext_iff,abs_le,OnBoard,KAdj]) <;> omega))

theorem pursue (strip : Strip) {n : ℕ} {s L : ℤ} (small : 11 ≤ s) (long : s+4 ≤ L)
    (board : 2*L+5 ≤ n) (k : ℕ) (i j x y : ℤ)
    (bank : 3*s+L+2 ≤ (k:ℤ)+j) (track : s+1 ≤ j ∧ i ≤ s+1 ∧ 1 ≤ i-x ∧ i-x ≤ 3)
    (dist : j+2 ≤ y) (side : 2 ≤ x ∧ (x=2 → i=5)) (cell : Cell s L x y) :
    Win n k (i,j) (s,L) (x,y) := by
  induction k generalizing i j x y with
  | zero => unfold Cell at cell;omega
  | succ k ih =>
    have box:=cell;unfold Cell at box
    by_cases wall : x=2
    · obtain ⟨_,at2⟩:=side
      have ei:=at2 wall
      subst x;subst i;exact westTwo small long board (by omega) (by omega)
    by_cases ready : y-j ≤ 3
    · exact seamSnap strip board (by omega) track (by omega) (Or.inl (by omega)) (by omega)
    have wm : WMove n (i,j) (s,L) (x,y) (x+2,j+1) (s,L) := by
      left;exact ⟨rfl,by coord,by coord,by coord,by coord,by coord⟩
    have spec := fun f g => @SkewPursuit.below_cage n s L (x+2) (j+1) x y f g (by omega) (by omega) (by omega) cell
    obtain ⟨f,g,z⟩:=cage_live (by omega) (by omega) cell
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(spec f g).2 z⟩,?_⟩
    rintro ⟨F,G⟩ bm
    obtain ⟨adj,p⟩ := (spec F G).1 bm
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    exact ⟨by unfold Cell at p;coord,ih (x+2) (j+1) F G (by omega) (by omega) (by omega) (by omega) p⟩

theorem entry (strip : Strip) {n s L D : ℕ} (small : 11 ≤ s) (long : s+4 ≤ L) (tall : 18 ≤ L)
    (board : 2*L+5 ≤ n) (x y : ℤ) (shape : (x=(s:ℤ)-2 ∧ y=(L:ℤ)-1) ∨ (x=(s:ℤ)-1 ∧ y=(L:ℤ)-2)) :
    Win n (2*s+L+1+D) (pair (s+1) (s+1)) (pair s L) (x,y) := by
  by_cases sep : (s:ℤ)+3 ≤ y
  · apply pursue strip (s:=(s:ℤ)) (L:=(L:ℤ)) (by omega) (by omega) (by omega)
    all_goals first | (unfold Cell;omega) | omega
  · apply seamSnap strip (s:=(s:ℤ)) (L:=(L:ℤ)) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)
end OMA.S_oeis_a225551.Seam