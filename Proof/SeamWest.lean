import Receipt
namespace OMA.S_oeis_a225551.Seam
open KnightRun StraightTurn DeepArrival
open private low_finish from Side
set_option maxHeartbeats 1000000
local macro "coords" : tactic => `(tactic| ((try simp [OnBoard,KAdj,Prod.ext_iff,abs_le]) <;> omega))

/-- First visit to file 2. The previous black file was 3, so the pursuing
king is on file 5. A northwest queen slide establishes a genuine three-file strip. -/
theorem westTwo {n k : ℕ} {s L j y : ℤ} (short : 11 ≤ s) (long : s+4 ≤ L)
    (board : 2*L+5 ≤ n) (rank : s+1 ≤ j ∧ j+2 ≤ y ∧ y<L)
    (budget : 3*s+(L-j)+2 ≤ k) :
    Win n k (5,j) (s,L) (2,y) := by
  let H:=L+s-3
  have wm : WMove n (j,5) (L,s) (y,2) (j,5) (H,3) := by
    right;refine ⟨rfl,by dsimp [H];coords,by coords,by coords,(1,-1),by decide,(s-3).toNat,by coords,
      by dsimp [H];coords,?_⟩
    intro t _ _;coords
  have spec := fun f g => @enter_cut n H 3 j 5 y 2 f g (by dsimp [H];omega) (by omega) (by omega)
    (by dsimp [H];omega)
  obtain ⟨f,g,move⟩ := cut_live (c:=H) (r:=3) (x:=y) (y:=2) (by dsimp [H];omega) (by omega) (by dsimp [H];omega)
  let t:=(max 1 (H-2-j)).toNat
  have p : Win n ((t+7)+1) (j,5) (L,s) (y,2) := by
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(spec f g).2 move⟩,?_⟩
    rintro ⟨F,G⟩ bm
    obtain ⟨adj,cell⟩ := (spec F G).1 bm
    simp [KAdj,abs_le,Prod.ext_iff] at adj
    refine ⟨by unfold Cell at cell;coords,?_⟩
    apply follow_two_sides (by dsimp [H];omega) (by omega)
      (fun i x y il _ lag p => low_finish (by dsimp [H];omega) (by omega) il lag p)
      t j 5 F G (by omega) (by omega) cell (by dsimp [t];omega)
    exact Or.inr (Or.inr (by dsimp [t];omega))
  exact liftBudget (swapWin p) (by dsimp [t,H];omega)
#print axioms westTwo
end OMA.S_oeis_a225551.Seam