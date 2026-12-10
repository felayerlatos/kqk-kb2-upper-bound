import Follow
import High
import Certificates
namespace OMA.S_oeis_a225551.StraightTurn
open KnightRun
open EdgeBridge (After tr)

/-- The whole first reply list for the two-rank queen switch, on every height.
Black starts strictly to the left, so the king above the queen cannot mask a
diagonal to the northwest. No appeal to a rook barrier on the far side. -/
theorem switch_moves {n : ℕ} {c r h x y : ℤ} (high : r+2 ≤ h) :
    BMove n (c,h) (c,r-2) (c-2,r-1) (x,y) ↔
    OnBoard n (x,y) ∧ ((x=c-3 ∧ (y=r-1 ∨ y=r)) ∨ (x=c-1 ∧ y=r)) := by
  constructor
  · rintro ⟨on,st,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st
    have miss := safe.resolve_left (by simp [Prod.ext_iff];omega)
    have fy : y≠r-2 := by
      rintro rfl;apply miss
      exact ⟨(-1,0),by decide,(c-x).toNat,by omega,by simp [Prod.ext_iff];omega,
        by intro t ht _;simp [Prod.ext_iff];omega⟩
    have dg : c-x≠y-(r-2) := by
      intro eq;apply miss
      exact ⟨(-1,1),by decide,(c-x).toNat,by omega,by simp [Prod.ext_iff];omega,
        by intro t ht _;simp [Prod.ext_iff];omega⟩
    exact ⟨on,by omega⟩
  · rintro ⟨on,opt⟩
    refine ⟨on,by simp [KAdj,Prod.ext_iff,abs_le];omega,by simp [Prod.ext_iff];omega,
      by simp [KAdj,Prod.ext_iff,abs_le];omega,Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

theorem switch_gate {n t : ℕ} {c r h : ℤ} (pos : 3 ≤ c ∧ c < n ∧ 3 ≤ r ∧ r+2 ≤ h ∧ h < n)
    (finish : ∀ x y : ℤ, ((x=c-3 ∧ (y=r-1 ∨ y=r)) ∨ (x=c-1 ∧ y=r)) →
      Win n t (c,h) (c,r-2) (x,y)) :
    Win n (t+1) (c,h) (c,r) (c-2,r-1) := by
  have leg : WMove n (c,h) (c,r) (c-2,r-1) (c,h) (c,r-2) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,
      by simp [Prod.ext_iff],?_⟩
    exact ⟨(0,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,by intro l hl hl';simp [Prod.ext_iff];omega⟩
  have spec := fun x y => @switch_moves n c r h x y (by omega)
  have live := (spec (c-3) r).2 ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,Or.inr rfl⟩⟩
  refine ⟨_,_,leg,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨x,y⟩ m
  have e := ((spec x y).1 m).2
  exact ⟨by simp [Prod.ext_iff];omega,finish x y e⟩

theorem sample_five {n : ℕ} (room : 7 < n) : Win n 5 (3,6) (3,4) (1,3) := by
  refine ⟨(3,6),(3,2),Or.inr ⟨rfl,by simp [OnBoard];omega,by decide,by decide,?_⟩,nine_after room⟩
  exact ⟨(0,-1),by decide,2,by decide,by decide,by intro l hl hl';simp [Prod.ext_iff];omega⟩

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

private theorem plant {n t : ℕ} {c r i x y m : ℤ} (room : c+4 < n)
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

/-- A timed reduction for *all* straight turns. The old queen file has been
eliminated from the local geometry; one paid horizontal move normalizes it.
The tail retains the actual board sides and current black rank. -/
theorem straight_local {n c r : ℕ} (hc : 3 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1) (room : c+4 < n)
    (finish : ∀ (i x y m : ℤ), 0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y →
      m=(if x+2=(c:ℤ) then 3 else 2) →
      After n (c+r) (i,(r:ℤ)+1) (x+m,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply straight_follow hc hr height (by omega)
  intro i x y wi on lag p
  let m : ℤ := if x+2=(c:ℤ) then 3 else 2
  apply plant (m:=m) (by omega) p (by dsimp [m];split_ifs <;> omega)
    (by dsimp [m];split_ifs <;> omega) (finish i x y m wi on lag p rfl) (by omega)

private theorem low_finish {n : ℕ} {c i x y : ℤ} (room : c+4 < n) (top : 7 < n)
    (wi : 0 ≤ i) (lag : |i-x| ≤ 1) (p : Cell c 3 x y) :
    Win n 7 (i,4) (c,3) (x,y) := by
  let m : ℤ := if x+2=c then 3 else 2
  have opt : m=2 ∨ m=3 := by dsimp [m];split_ifs <;> omega
  have diff : c≠x+m := by dsimp [m];split_ifs <;> omega
  apply plant room p diff opt _ (by omega)
  unfold Cell at p
  exact reset_after (by omega) top wi (by omega) lag (by omega) opt

/-- Unbounded c, no fixed-corner offsets. The white king's distance to the
black king grows with c. The certificate on the last three ranks is uniform. -/
theorem low_straight {n c : ℕ} (base : 3 ≤ c) (room : c+4 < n) :
    Win n (c+6) ((c:ℤ),(c:ℤ)+3) (c,3) ((c:ℤ)-2,2) := by
  have endgame (i x y : ℤ) (wi : 0 ≤ i) (_ : i < n) (lag : |i-x| ≤ 1) (p : Cell c 3 x y) :=
    low_finish (n:=n) (by omega) (by omega) wi lag p
  have h := follow_cage (n:=n) (c:=(c:ℤ)) (r:=3) (by omega) (by omega) endgame (c-1)
    c ((c:ℤ)+3) ((c:ℤ)-2) 2 (by omega) (by omega) (by unfold Cell;omega)
    (by omega) (Or.inr (by omega))
  convert h using 1; omega

/-- All possible straight turns at s=5 discharge the old callback. -/
theorem all_five {n : ℕ} (room : 7 < n) (j : ℕ) (hj : j ≤ 1) :
    Win n (j+9) (3,6) (3,(j:ℤ)+3) (1,(j:ℤ)+2) := by
  interval_cases j
  · exact low_straight (c:=3) (by decide) room
  · exact liftBudget (sample_five room) (by decide)

/-- Exact budget of the translated high branch, including both direct escapes. -/
theorem high_split {n c : ℕ} (hc : 4 ≤ c) (room : c+3 < n)
    (outer : ∀ y : ℤ, y=c ∨ y=(c:ℤ)+1 →
      Win n (3*c) ((c:ℤ),(c:ℤ)+3) (c,(c:ℤ)-1) ((c:ℤ)-3,y))
    (narrow : ∀ x y : ℤ, ((x=(c:ℤ)-4 ∧ y=c) ∨ (x=(c:ℤ)-3 ∧ y=(c:ℤ)-1)) →
      Win n (3*c-3) ((c:ℤ)-2,(c:ℤ)+2) ((c:ℤ)-2,(c:ℤ)+1) (x,y)) :
    Win n (3*c+1) ((c:ℤ),(c:ℤ)+3) (c,(c:ℤ)+1) ((c:ℤ)-2,(c:ℤ)) := by
  have split := @switch_gate n (3*c) (c:ℤ) ((c:ℤ)+1) ((c:ℤ)+3) (by omega)
  have w : Win n (3*c) ((c:ℤ),(c:ℤ)+3) (c,(c:ℤ)-1) ((c:ℤ)-1,(c:ℤ)+1) := by
    have h := @high_return n (3*c-3) (c:ℤ) ((c:ℤ)+1) (by omega)
    simp only [show (c:ℤ)+1+2=(c:ℤ)+3 by omega,show (c:ℤ)+1+1=(c:ℤ)+2 by omega,
      show (c:ℤ)+1-2=(c:ℤ)-1 by omega,show (c:ℤ)+1-1=(c:ℤ) by omega,
      show 3*c-3+3=3*c by omega] at h
    exact h narrow
  simp only [show (c:ℤ)+1-1=(c:ℤ) by omega,show (c:ℤ)+1-2=(c:ℤ)-1 by omega] at split
  apply split
  intro x y e
  rcases e with ⟨rfl,side⟩|⟨rfl,rfl⟩
  · exact outer y side
  · exact w

#print axioms all_five
#print axioms high_split
#print axioms sample_five
#print axioms switch_gate
#print axioms straight_local
#print axioms low_straight
end OMA.S_oeis_a225551.StraightTurn
