import U110Policy

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk near neighbor_ok neighbors along)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

/-- Keeping the actual west floor while forgetting the north floor
is exact whenever every adjacent square is above that floor. -/
theorem verticalMenu {n : ℕ} {x y Y : ℤ} {u v b f : P}
    (north0 : 1≤Y+b.2) (north : 1≤y+b.2)
    (far : x+b.1+1<(n:ℤ) ∧ y+b.2+1<n) :
    f∈menu110 x Y u v b ↔
      BMove n (shift110 x y u) (shift110 x y v) (shift110 x y b) (shift110 x y f) := by
  rw [← blackShift110 far]
  constructor <;> intro h
  all_goals
    obtain ⟨inList,cond⟩ := List.mem_filter.mp h
    have close : -1 ≤ b.2 - f.2 ∧ b.2 - f.2 ≤ 1 := by
      have t := neighbor_ok.mp inList
      simp only [near,decide_eq_true_eq,abs_le] at t
      omega
    have Y0 : 0≤Y+f.2 := by omega
    have y0 : 0≤y+f.2 := by omega
    refine List.mem_filter.mpr ⟨inList,?_⟩
    simpa [floors110,Y0,y0] using cond

def tailEdgeNW (D : Read110) (N : ℕ) (r : Row110) (d : P) : Bool :=
  let j := r.next (slot110 d)
  let s := D j
  decide (j<N) && matches110 r s d &&
    decide ((s.x:ℤ)=(r.x:ℤ)+d.1 ∧ s.rank<r.rank)

def tailCheckNW (D : Read110) (N i : ℕ) : Bool :=
  let r := D i
  let xs := allows110 r.x 1 r
  decide (0<r.rank ∧ r.x≤12) &&
  geomWhite110 r.w r.q zero110 r.u r.v &&
  fit110 (-6) 7 r.u && fit110 (-6) 7 r.v &&
  decide (0≤(r.x:ℤ)+r.u.1 ∧ 0≤(r.x:ℤ)+r.v.1) &&
  live110 r xs && xs.all (tailEdgeNW D N r)

/-- A finite descending-rank strategy transfer. The west boundary is
at x=0 exactly; neither north, south nor right moves are removed. -/
theorem tailSoundNW (D : Read110) (N : ℕ)
    (pack : ∀ j<N, tailCheckNW D N j=true) (n : ℕ) (large : 21≤n) :
    ∀ k : ℕ, ∀ {j : ℕ} {y : ℤ}, j<N → (D j).rank=k →
      (k:ℤ)+7≤y → y+(k:ℤ)+7<n →
      Win n k (shift110 (D j).x y (D j).w) (shift110 (D j).x y (D j).q) ((D j).x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j y jN rk low high
    have spec := pack j jN
    simp only [tailCheckNW,Bool.and_eq_true,decide_eq_true_eq] at spec
    let r := D j
    change r.rank=k at rk
    rcases spec with ⟨⟨⟨⟨⟨⟨good,step⟩,bu⟩,bv⟩,floors⟩,live⟩,children⟩
    change Win n k (shift110 r.x y r.w) (shift110 r.x y r.q) (r.x,y)
    have pos : 0<k := by dsimp [r] at *;omega
    have U : OnBoard n (shift110 r.x y r.u) := by
      have h : -6≤r.u.1 ∧ r.u.1≤7 ∧ -6≤r.u.2 ∧ r.u.2≤7 := of_decide_eq_true bu
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have V : OnBoard n (shift110 r.x y r.v) := by
      have h : -6≤r.v.1 ∧ r.v.1≤7 ∧ -6≤r.v.2 ∧ r.v.2≤7 := of_decide_eq_true bv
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
        simp only [tailEdgeNW,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨pass,nc,ww,qq⟩,xx,cash⟩ := e
        let l := r.next (slot110 d)
        change l<N at pass
        change (D l).w=minus110 r.u d at ww
        change (D l).q=minus110 r.v d at qq
        change ((D l).x:ℤ)=(r.x:ℤ)+d.1 at xx
        change (D l).rank<r.rank at cash
        have lips := neighborBounds110 m
        refine ⟨fun eq=>nc (shiftInj110.mp eq),?_⟩
        have a := ih (D l).rank (by omega) pass rfl (y:=y+d.2)
          (by omega) (by omega)
        rw [xx,ww,qq,linkShift110,linkShift110] at a
        have B : (r.x+d.1,y+d.2)=shift110 r.x y d := rfl
        rw [B] at a
        exact liftBudget a (by omega)

#print axioms verticalMenu
#print axioms tailSoundNW
end OMA.S_oeis_a225551.NearWestTrial
