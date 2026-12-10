import NearWestStrip

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000

def padEdgeNW (D : Read110) (N : ℕ) (r : Row110) (d : P) : Bool :=
  let j := r.next (slot110 d)
  let s := D j
  decide (j<N) && matches110 r s d &&
    decide ((s.x:ℤ)=(r.x:ℤ)+d.1 ∧ s.rank<r.rank ∧
      (s.north:ℤ)≤(r.north:ℤ)+d.2 ∧ (s.west:ℤ)+d.2≤(r.west:ℤ))

def padCheckNW (D : Read110) (N i : ℕ) : Bool :=
  let r := D i
  let xs := allows110 r.x 1 r
  decide (0<r.rank ∧ r.x≤13) &&
  geomWhite110 r.w r.q zero110 r.u r.v &&
  decide (0≤(r.x:ℤ)+r.u.1 ∧ 0≤(r.x:ℤ)+r.v.1 ∧ r.u.1≤11 ∧ r.v.1≤11) &&
  decide (1≤r.north ∧ 1≤r.west ∧ -(r.north:ℤ)≤r.u.2 ∧ -(r.north:ℤ)≤r.v.2 ∧
    r.u.2≤(r.west:ℤ) ∧ r.v.2≤(r.west:ℤ)) &&
  live110 r xs && xs.all (padEdgeNW D N r)

/-- The stored north/south margins include every real reply and every
white destination in the strictly descending certificate. The proof does
not assume that Black moves at worst one rank per whole remaining DTM. -/
theorem padSoundNW (D : Read110) (N : ℕ)
    (pack : ∀ j<N, padCheckNW D N j=true) (n : ℕ) (large : 25≤n) :
    ∀ k : ℕ, ∀ {j : ℕ} {y : ℤ}, j<N → (D j).rank=k →
      ((D j).north:ℤ)≤y → y+((D j).west:ℤ)<n →
      Win n k (shift110 (D j).x y (D j).w) (shift110 (D j).x y (D j).q) ((D j).x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j y jN rk low high
    have spec := pack j jN
    simp only [padCheckNW,Bool.and_eq_true,decide_eq_true_eq] at spec
    let r := D j
    change r.rank=k at rk
    rcases spec with ⟨⟨⟨⟨⟨good,step⟩,cols⟩,floors⟩,live⟩,children⟩
    change Win n k (shift110 r.x y r.w) (shift110 r.x y r.q) (r.x,y)
    have pos : 0<k := by dsimp [r] at *;omega
    have U : OnBoard n (shift110 r.x y r.u) := by
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have V : OnBoard n (shift110 r.x y r.v) := by
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have menu (d : P) : d∈allows110 r.x 1 r ↔
        BMove n (shift110 r.x y r.u) (shift110 r.x y r.v)
          (shift110 r.x y zero110) (shift110 r.x y d) :=
      verticalMenu (by simp [zero110]) (by simp [zero110];omega)
        (by simp [zero110];dsimp [r] at *;omega)
    cases k with
    | zero => omega
    | succ k =>
      have start : shift110 r.x y zero110=((r.x:ℤ),y) := by simp [shift110,zero110]
      rw [←start]
      refine ⟨_,_,whiteShift110 U V step,?_,?_⟩
      · simp only [live110,Bool.or_eq_true,Bool.not_eq_true'] at live
        rcases live with check|nonempty
        · exact Or.inl (attackShift110.mp check)
        · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using nonempty)
          exact Or.inr ⟨shift110 r.x y z,(menu z).1 mem⟩
      · intro d0 hm
        obtain ⟨d,rfl⟩ := unshift110 r.x y d0
        have m := (menu d).2 hm
        have e := List.all_eq_true.mp children d m
        simp only [padEdgeNW,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨pass,nc,ww,qq⟩,xx,cash,needN,needS⟩ := e
        let l := r.next (slot110 d)
        change l<N at pass
        change (D l).w=minus110 r.u d at ww
        change (D l).q=minus110 r.v d at qq
        change ((D l).x:ℤ)=(r.x:ℤ)+d.1 at xx
        change (D l).rank<r.rank at cash
        change ((D l).north:ℤ)≤(r.north:ℤ)+d.2 at needN
        change ((D l).west:ℤ)+d.2≤(r.west:ℤ) at needS
        refine ⟨fun eq=>nc (shiftInj110.mp eq),?_⟩
        have a := ih (D l).rank (by omega) pass rfl (y:=y+d.2)
          (by dsimp [r] at *;omega) (by dsimp [r] at *;omega)
        rw [xx,ww,qq,linkShift110,linkShift110] at a
        have B : (r.x+d.1,y+d.2)=shift110 r.x y d := rfl
        rw [B] at a
        exact liftBudget a (by omega)

#print axioms padSoundNW
end OMA.S_oeis_a225551.NearWestTrial
