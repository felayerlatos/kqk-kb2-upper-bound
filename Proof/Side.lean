import Result
namespace OMA.S_oeis_a225551.TimedHandoff
open StraightTurn KnightRun
open EdgeBridge (After tr)
private theorem reset_after {n : ℕ} {i x y m : ℤ} (wide : x+5 < n) (top : 7 < n)
    (wi : 0 ≤ i) (bx : 0 ≤ x) (lag : |i-x| ≤ 1) (row : 0 ≤ y ∧ y ≤ 2) (off : m=2 ∨ m=3) :
    After n 6 (i,4) (x+m,3) (x,y) := by
  have core : After n 6 (tr x (i-x,4)) (tr x (m,3)) (tr x (0,y)) := by
    rw [abs_le] at lag
    by_cases near : x < 5
    · have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl
      · exact strip0 (a:=0) (by norm_num [Fits]; omega) _ m y (by omega) off row
      · exact strip1 (a:=1) (by norm_num [Fits]; omega) _ m y (by omega) off row
      · exact strip2 (a:=2) (by norm_num [Fits]; omega) _ m y (by omega) off row
      · exact strip3 (a:=3) (by norm_num [Fits]; omega) _ m y (by omega) off row
      · exact strip4 (a:=4) (by norm_num [Fits]; omega) _ m y (by omega) off row
    · exact strip5 (by norm_num [Fits]; omega) _ m y (by omega) off row
  simpa [tr] using core

theorem plant {n t : ℕ} {c r i x y m : ℤ} (room : c+4 < n)
    (p : Cell c r x y) (different : c ≠ x+m) (off : m=2 ∨ m=3)
    (after : After n t (i,r+1) (x+m,r) (x,y)) (rank : r < n) :
    Win n (t+1) (i,r+1) (c,r) (x,y) := by
  unfold Cell at p
  have leg : WMove n (i,r+1) (c,r) (x,y) (i,r+1) (x+m,r) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],
      by simp [Prod.ext_iff];omega,?_⟩
    by_cases lt : c < x+m
    · exact ⟨(1,0),by decide,(x+m-c).toNat,by omega,by simp [Prod.ext_iff];omega,
        by intro l _ _;simp [Prod.ext_iff];omega⟩
    · exact ⟨(-1,0),by decide,(c-(x+m)).toNat,by omega,by simp [Prod.ext_iff];omega,
        by intro l _ _;simp [Prod.ext_iff];omega⟩
  exact ⟨_,_,leg,after⟩

private theorem low_finish {n : ℕ} {c i x y : ℤ} (room : c+4 < n) (top : 7 < n)
    (wi : 0 ≤ i) (lag : |i-x| ≤ 1) (p : Cell c 3 x y) :
    Win n 7 (i,4) (c,3) (x,y) := by
  let m : ℤ := if x+2=c then 3 else 2
  have opt : m=2 ∨ m=3 := by dsimp [m];split_ifs <;> omega
  have diff : c≠x+m := by dsimp [m];split_ifs <;> omega
  apply plant room p diff opt _ (by omega)
  unfold Cell at p
  exact reset_after (by omega) top wi (by omega) lag (by omega) opt


private theorem entering {n : ℕ} {c r i h x y f g : ℤ} (hc : c < n) (hr : r < n)
    (high : r < h) (cell : 0 ≤ x ∧ x+2 ≤ c ∧ 0 ≤ y ∧ y < r) :
    BMove n (i,h) (c,r) (x,y) (f,g) ↔ KAdj (x,y) (f,g) ∧ Cell c r f g := by
  unfold Cell at *
  constructor
  · rintro ⟨on,k,_,_,hit⟩
    have step := k
    simp [KAdj,Prod.ext_iff,abs_le] at step
    have safe := hit.resolve_left (by simp [Prod.ext_iff];omega)
    have back : rear (i,h) c r := Or.inr high
    have fx : f≠c := by
      rintro rfl; exact safe (southFile back (by omega))
    have gy : g≠r := by
      rintro rfl; apply safe
      refine ⟨(-1,0),by decide,(c-f).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
      intro l _ _;simp [Prod.ext_iff];omega
    have dg : c-f≠r-g := fun eq => safe (southDiag back (by omega) eq)
    simp [OnBoard] at on
    exact ⟨k,by omega⟩
  · rintro ⟨k,cg⟩
    refine ⟨by simp [OnBoard];omega,k,by simp [Prod.ext_iff];omega,
      by simp [KAdj,Prod.ext_iff,abs_le];omega,Or.inr ?_⟩
    intro hit;have := rayShape hit;omega


private theorem walk {n r : ℕ} (hr : 3 ≤ r) (wide : r+4 < n) (top : 7 < n)
    (k : ℕ) (i x y : ℤ) (pos : 0 ≤ i ∧ i+(k:ℤ)=4) (p : Cell 3 r x y) :
    Win n (k+(r+7)) (i,(r:ℤ)+1) (3,r) (x,y) := by
  induction k generalizing i x y with
  | zero =>
    have ii : i=4 := by omega
    subst i
    have endgame (j a b : ℤ) (wj : 0 ≤ j) (_ : j < n) (lag : |j-a| ≤ 1) (e : Cell r 3 a b) :=
      low_finish (n:=n) (by omega) top wj lag e
    have sw : Cell r 3 y x := by unfold Cell at *;omega
    have H := follow_cage (n:=n) (c:=(r:ℤ)) (r:=3) (by omega) (by omega) endgame r
      ((r:ℤ)+1) 4 y x (by omega) (by omega) sw (by omega) (Or.inr (by unfold Cell at sw;omega))
    simpa using swapWin H
  | succ k ih =>
    have cp := p;unfold Cell at cp
    have leg : WMove n (i,(r:ℤ)+1) (3,r) (x,y) (i+1,(r:ℤ)+1) (3,r) := by
      left;refine ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],
        by simp [Prod.ext_iff],by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
    have rel := fun f g => @cage_move n 3 (r:ℤ) (i+1) ((r:ℤ)+1) x y f g (by omega)
      (by omega) (by omega) p
    obtain ⟨f,g,lg⟩ := cage_live (by decide) (by omega) p
    rw [Nat.succ_add]
    refine ⟨_,_,leg,Or.inr ⟨(f,g),(rel f g).2 lg⟩,?_⟩
    rintro ⟨a,b⟩ bm
    obtain ⟨_,next⟩ := (rel a b).1 bm
    exact ⟨by unfold Cell at next;simp [Prod.ext_iff];omega,ih (i+1) a b (by omega) next⟩

/-- On the first two physical files, switch to a genuine three-file cage.
The old cage can be arbitrarily tall. Counts planting, support and the entire finish. -/
theorem side_handoff {n c r : ℕ} {i x y : ℤ} (hc : 4 ≤ c) (hr : 3 ≤ r)
    (wide : c+4 < n) (high : r+4 < n) (wi : 0 ≤ i) (lag : |i-x| ≤ 1)
    (p : Cell c r x y) (side : x ≤ 1) :
    Win n (1+(4-i).toNat+(r+7)) (i,(r:ℤ)+1) (c,r) (x,y) := by
  have cp := p;unfold Cell at cp
  have im : i ≤ 2 := by rw [abs_le] at lag;omega
  have opt : 3-x=2 ∨ 3-x=3 := by omega
  have off : x+(3-x)=3 := by omega
  rw [show 1+(4-i).toNat+(r+7) = ((4-i).toNat+(r+7))+1 by omega]
  apply plant (m:=3-x) (by omega) p (by omega) opt _ (by omega)
  rw [off]
  have rel := fun f g => @entering n 3 (r:ℤ) i ((r:ℤ)+1) x y f g (by omega)
    (by omega) (by omega) (by omega)
  have live : ∃ f g, KAdj (x,y) (f,g) ∧ Cell 3 r f g := by
    let z := if y=0 then 1 else y-1
    have zbound : 0 ≤ z ∧ z < r ∧ |y-z| ≤ 1 ∧ y≠z := by dsimp [z];split_ifs <;> simp only [abs_le] <;> omega
    by_cases d : 3-x = (r:ℤ)-z
    · exact ⟨x+1,z,by simp [KAdj,Prod.ext_iff,abs_le];omega,by unfold Cell;omega⟩
    · exact ⟨x,z,by simp [KAdj,Prod.ext_iff,abs_le];omega,by unfold Cell;omega⟩
  obtain ⟨f,g,hg⟩ := live
  refine ⟨Or.inr ⟨(f,g),(rel f g).2 hg⟩,?_⟩
  rintro ⟨a,b⟩ bm
  obtain ⟨_,next⟩ := (rel a b).1 bm
  exact ⟨by unfold Cell at next;simp [Prod.ext_iff];omega,walk hr high (by omega)
    (4-i).toNat i a b (by omega) next⟩
#print axioms side_handoff
end OMA.S_oeis_a225551.TimedHandoff
