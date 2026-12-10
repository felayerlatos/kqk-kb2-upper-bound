import NearWestDeepBook

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 14000000

def cornerEdgeNW (D : Read110) (N : ℕ) (r : Row110) (d : P) : Bool :=
  let j := r.next (slot110 d)
  let s := D j
  decide (j<N) && matches110 r s d &&
    decide ((s.x:ℤ)=(r.x:ℤ)+d.1 ∧ (s.y:ℤ)=(r.y:ℤ)+d.2 ∧ s.rank<r.rank)

def cornerCheckNW (D : Read110) (N i : ℕ) : Bool :=
  let r := D i
  let xs := allows110 r.x r.y r
  decide (0<r.rank ∧ r.x≤13 ∧ r.y≤30) &&
  geomWhite110 r.w r.q zero110 r.u r.v &&
  fit110 (-6) 11 r.u && fit110 (-6) 11 r.v &&
  floors110 r.x r.y r.u && floors110 r.x r.y r.v &&
  live110 r xs && xs.all (cornerEdgeNW D N r)

/-- Transfer the policy with two genuine zero-coordinate edges.
The other true edges are far outside every move and are not modeled
as artificial barriers by the search or by this verification. -/
theorem cornerSoundNW (D : Read110) (N : ℕ)
    (pack : ∀ j<N, cornerCheckNW D N j=true) (n : ℕ) (large : 42≤n) :
    ∀ k : ℕ, ∀ {j : ℕ}, j<N → (D j).rank=k →
      Win n k (shift110 (D j).x (D j).y (D j).w)
        (shift110 (D j).x (D j).y (D j).q) ((D j).x,(D j).y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j jN rk
    have spec := pack j jN
    simp only [cornerCheckNW,Bool.and_eq_true,decide_eq_true_eq] at spec
    let r := D j
    change r.rank=k at rk
    rcases spec with ⟨⟨⟨⟨⟨⟨⟨good,step⟩,bu⟩,bv⟩,fu⟩,fv⟩,live⟩,children⟩
    change Win n k (shift110 r.x r.y r.w) (shift110 r.x r.y r.q) (r.x,r.y)
    have pos : 0<k := by dsimp [r] at *;omega
    have U : OnBoard n (shift110 r.x r.y r.u) := by
      have h : -6≤r.u.1 ∧ r.u.1≤11 ∧ -6≤r.u.2 ∧ r.u.2≤11 := of_decide_eq_true bu
      have f : 0≤(r.x:ℤ)+r.u.1 ∧ 0≤(r.y:ℤ)+r.u.2 := of_decide_eq_true fu
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have V : OnBoard n (shift110 r.x r.y r.v) := by
      have h : -6≤r.v.1 ∧ r.v.1≤11 ∧ -6≤r.v.2 ∧ r.v.2≤11 := of_decide_eq_true bv
      have f : 0≤(r.x:ℤ)+r.v.1 ∧ 0≤(r.y:ℤ)+r.v.2 := of_decide_eq_true fv
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have menu (d : P) : d∈allows110 r.x r.y r ↔
        BMove n (shift110 r.x r.y r.u) (shift110 r.x r.y r.v)
          (shift110 r.x r.y zero110) (shift110 r.x r.y d) :=
      blackShift110 (by simp [zero110];dsimp [r] at *;omega)
    cases k with
    | zero => omega
    | succ k =>
      have start : shift110 r.x r.y zero110=((r.x:ℤ),(r.y:ℤ)) := by simp [shift110,zero110]
      rw [←start]
      refine ⟨_,_,whiteShift110 U V step,?_,?_⟩
      · simp only [live110,Bool.or_eq_true,Bool.not_eq_true'] at live
        rcases live with check|nonempty
        · exact Or.inl (attackShift110.mp check)
        · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using nonempty)
          exact Or.inr ⟨shift110 r.x r.y z,(menu z).1 mem⟩
      · intro d0 hm
        obtain ⟨d,rfl⟩ := unshift110 r.x r.y d0
        have m := (menu d).2 hm
        have e := List.all_eq_true.mp children d m
        simp only [cornerEdgeNW,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨pass,nc,ww,qq⟩,xx,yy,cash⟩ := e
        let l := r.next (slot110 d)
        change l<N at pass
        change (D l).w=minus110 r.u d at ww
        change (D l).q=minus110 r.v d at qq
        change ((D l).x:ℤ)=(r.x:ℤ)+d.1 at xx
        change ((D l).y:ℤ)=(r.y:ℤ)+d.2 at yy
        change (D l).rank<r.rank at cash
        refine ⟨fun eq=>nc (shiftInj110.mp eq),?_⟩
        have a := ih (D l).rank (j:=l) (by omega) pass rfl
        rw [xx,yy,ww,qq,linkShift110,linkShift110] at a
        have B : ((r.x:ℤ)+d.1,(r.y:ℤ)+d.2)=shift110 r.x r.y d := rfl
        rw [B] at a
        exact liftBudget a (by omega)

#print axioms cornerSoundNW
end OMA.S_oeis_a225551.NearWestTrial
