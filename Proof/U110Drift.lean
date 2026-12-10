import U110Policy

namespace OMA.S_oeis_a225551.SolUpper110
open EdgeBridge (near neighbor_ok)
open KnightRun
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

/-- The slope in the relative frame is four units per taxicab
step and three units per actual White turn. A Black step can increase
one distance. The correction is evaluated at the actual successor. -/
theorem driftWin110 (D T : Read110) (ND NT : ℕ)
    (dt : ∀ j<ND, checkDrift110 D T ND NT j=true)
    (tt : ∀ j<NT, checkTail110 T NT j=true) {n limit : ℕ}
    (size : 3*(limit:ℤ)+84<4*(n:ℤ)) :
    ∀ k : ℕ, ∀ {i : ℕ} {x y : ℤ}, i<ND → k≤limit →
      7≤x → 7≤y → 4*(x+y)+((D i).rank:ℤ)+12≤3*(k:ℤ) →
      Win n k (shift110 x y (D i).w) (shift110 x y (D i).q) (x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i x y ii cap bx by0 paid
    let r := D i
    change 4*(x+y)+(r.rank:ℤ)+12≤3*(k:ℤ) at paid
    have xf : x+31<(n:ℤ) := by omega
    have yf : y+31<(n:ℤ) := by omega
    have positive : 0<k := by omega
    have spec := dt i ii
    simp only [checkDrift110,Bool.and_eq_true,decide_eq_true_eq] at spec
    rcases spec with ⟨⟨⟨⟨⟨⟨step,bu⟩,bv⟩,live⟩,edges⟩,north⟩,west⟩
    change Win n k (shift110 x y r.w) (shift110 x y r.q) (x,y)
    by_cases X : x=7
    · simp only [checkLink110,if_true,decide_eq_true_eq] at west
      obtain ⟨valid,px,py,le,money,ww,qq⟩ := west
      have t := tails110 T NT tt n (T r.west).rank (j:=r.west) (x:=y) (y:=x)
        valid rfl (by dsimp [r] at *;omega) (by dsimp [r] at *;omega)
        (by dsimp [r] at *;omega) (by dsimp [r] at *;omega)
      change (T r.west).w=transpose110 r.w at ww
      change (T r.west).q=transpose110 r.q at qq
      rw [ww,qq] at t
      have more : (T r.west).rank≤k := by dsimp [r] at *;omega
      simpa [transpose110,shift110,Prod.swap] using liftBudget (swapWin t) more
    by_cases Y : y=7
    · simp only [checkLink110,if_false,Bool.false_eq_true,decide_eq_true_eq] at north
      obtain ⟨valid,px,py,le,money,ww,qq⟩ := north
      have t := tails110 T NT tt n (T r.north).rank (j:=r.north) (x:=x) (y:=y)
        valid rfl (by dsimp [r] at *;omega) (by dsimp [r] at *;omega)
        (by dsimp [r] at *;omega) (by dsimp [r] at *;omega)
      change (T r.north).w=r.w at ww
      change (T r.north).q=r.q at qq
      rw [ww,qq] at t
      exact liftBudget t (by dsimp [r] at *;omega)
    have U : OnBoard n (shift110 x y r.u) := by
      have R := of_decide_eq_true bu
      simp only [OnBoard,shift110]
      dsimp [r] at *;omega
    have V : OnBoard n (shift110 x y r.v) := by
      have R := of_decide_eq_true bv
      simp only [OnBoard,shift110]
      dsimp [r] at *;omega
    have menu (d : P) : d∈allows110 1 1 r ↔ BMove n (shift110 x y r.u)
        (shift110 x y r.v) (shift110 x y zero110) (shift110 x y d) := by
      rw [←blackShift110 (by simp [zero110];omega)]
      exact menuSat110 (by simp [zero110];omega)
    cases k with
    | zero => omega
    | succ k =>
      have startB : shift110 x y zero110=(x,y) := by simp [shift110,zero110]
      rw [←startB]
      refine ⟨_,_,whiteShift110 U V step,?_,?_⟩
      · have notempty : (allows110 1 1 r) ≠ [] := by
          intro eq
          change (!decide ((allows110 1 1 r).isEmpty=true))=true at live
          simp [eq] at live
        obtain ⟨d,m⟩ := List.exists_mem_of_ne_nil _ notempty
        exact Or.inr ⟨shift110 x y d,(menu d).1 m⟩
      · intro d0 bm
        obtain ⟨d,rfl⟩ := unshift110 x y d0
        have m := (menu d).2 bm
        have lips := neighborBounds110 m
        have e := List.all_eq_true.mp edges d m
        simp only [checkDriftEdge110,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨bound,nc,ww,qq⟩,coin⟩ := e
        let j := r.next (slot110 d)
        change j<ND at bound
        change 3+4*(d.1+d.2)+((D j).rank:ℤ)≤(r.rank:ℤ) at coin
        have w := ih k (by omega) (i:=j) (x:=x+d.1) (y:=y+d.2) bound
          (by omega) (by omega) (by omega) (by omega)
        change (D j).w=minus110 r.u d at ww
        change (D j).q=minus110 r.v d at qq
        rw [ww,qq,linkShift110,linkShift110] at w
        refine ⟨fun eq => nc (shiftInj110.mp eq),?_⟩
        have final : (x+d.1,y+d.2)=shift110 x y d := rfl
        simpa only [final] using w

#print axioms driftWin110
end OMA.S_oeis_a225551.SolUpper110
