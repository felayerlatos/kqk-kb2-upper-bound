import CenterLink
import Follow
namespace OMA.S_oeis_a225551.SouthSupport
open KnightRun StraightTurn
set_option linter.unnecessarySeqFocus false

private theorem liveTwo {c r x y : ℤ} (cw : 2≤c) (rh : 2≤r) (p : Cell c r x y) :
    ∃ f g, KAdj (x,y) (f,g) ∧ Cell c r f g := by
  unfold Cell at p
  let f := if x=0 then 1 else x-1
  let g := if y=0 then 1 else y-1
  have hf : 0 ≤ f ∧ f<c ∧ f≠x ∧ |x-f|≤1 := by dsimp [f];split_ifs <;> simp only [abs_le] <;> omega
  have hg : 0 ≤ g ∧ g<r ∧ g≠y ∧ |y-g|≤1 := by dsimp [g];split_ifs <;> simp only [abs_le] <;> omega
  by_cases diag : c-f=r-y
  · exact ⟨f,g,by simp [KAdj,Prod.ext_iff,abs_le] at *;omega,by unfold Cell;omega⟩
  · exact ⟨f,y,by simp [KAdj,Prod.ext_iff,abs_le] at *;omega,by unfold Cell;omega⟩

/-- Coordinates transposed: the second coordinate is distance from the east edge. -/
private theorem advance {n k : ℕ} {c r h v u f g : ℤ}
    (geo : 2≤c ∧ c+2≤h ∧ h<n ∧ 2≤r ∧ r<n)
    (rank : 0≤u ∧ u<n ∧ |v-u|≤1) (cell : Cell r c g f)
    (tail : ∀ y x, Cell r c y x → Win n k (u,h-1) (r,c) (y,x)) :
    Win n (k+1) (v,h) (r,c) (g,f) := by
  have bounds:=cell
  unfold Cell at bounds
  have mv : WMove n (v,h) (r,c) (g,f) (u,h-1) (r,c) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le] at *;omega,
      by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
  have spec:=fun y x => @cage_move n r c u (h-1) g f y x (by omega) (by omega) (by omega) cell
  obtain ⟨y,x,can⟩:=liveTwo (by omega) (by omega) cell
  refine ⟨_,_,mv,Or.inr ⟨(y,x),(spec y x).2 can⟩,?_⟩
  rintro ⟨b,a⟩ bm
  have p:=((spec b a).1 bm).2
  exact ⟨by unfold Cell at p;simp [Prod.ext_iff];omega,tail b a p⟩

theorem approach {n tail : ℕ} {c r d : ℤ}
    (board : 2≤c ∧ c+1≤d ∧ d<n ∧ 2≤r ∧ r<n ∧ 2<n)
    (finish : ∀ y x, Cell r c y x → Win n tail (2,d) (r,c) (y,x))
    (j : ℕ) (v h g f : ℤ) (dist : h=d+j ∧ h<n ∧ 0≤v ∧ v<n ∧ |v-2|≤j)
    (cell : Cell r c g f) : Win n (j+tail) (v,h) (r,c) (g,f) := by
  induction j generalizing v h g f with
  | zero =>
    have hv : v=2 := by simp only [abs_le] at dist;omega
    have hh : h=d := by omega
    simpa [hv,hh] using finish g f cell
  | succ j ih =>
    let u:=if v<2 then v+1 else if 2<v then v-1 else v
    have good : 0≤u ∧ u<n ∧ |v-u|≤1 ∧ |u-2|≤j := by
      dsimp [u];split_ifs <;> simp only [abs_le] at * <;> omega
    rw [Nat.succ_add]
    apply advance (u:=u) (by omega) (by omega) cell
    exact fun y x p => ih u (h-1) y x (by omega) p

/-- Choose the first supporting rank explicitly. This permits an immediate down-step
even from rank 2 when there is enough run left to rise back to rank 2. -/
theorem firstRank {n tail : ℕ} {c r d h v u f g : ℤ}
    (board : 2≤c ∧ c+1≤d ∧ d<h ∧ h<n ∧ 2≤r ∧ r<n ∧ 2<n)
    (rank : 0≤u ∧ u<n ∧ |v-u|≤1 ∧ |u-2|≤h-d-1)
    (cell : Cell r c g f)
    (finish : ∀ y x, Cell r c y x → Win n tail (2,d) (r,c) (y,x)) :
    EdgeBridge.After n ((h-d-1).toNat+tail) (u,h-1) (r,c) (g,f) ∧
    WMove n (v,h) (r,c) (g,f) (u,h-1) (r,c) := by
  have bounds:=cell
  unfold Cell at bounds
  have spec:=fun y x => @cage_move n r c u (h-1) g f y x (by omega) (by omega) (by omega) cell
  obtain ⟨y,x,can⟩:=liveTwo (by omega) (by omega) cell
  refine ⟨⟨Or.inr ⟨(y,x),(spec y x).2 can⟩,?_⟩,?_⟩
  · rintro ⟨b,a⟩ bm
    have p:=((spec b a).1 bm).2
    exact ⟨by unfold Cell at p;simp [Prod.ext_iff];omega,
      approach (by omega) finish _ _ _ _ _ (by omega) p⟩
  · left;refine ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le] at *;omega,
      by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩

#print axioms approach
#print axioms firstRank
end OMA.S_oeis_a225551.SouthSupport
