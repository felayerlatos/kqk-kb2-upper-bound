import U110Policy

namespace OMA.S_oeis_a225551.SolUpper111
open SolUpper110
open EdgeBridge (atk near neighbor_ok neighbors)
open KnightRun
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000

/-- Same true-edge format as upper110, with one extra left
relative file and a declared rank cap of 26. -/
def checkTailEdge111 (D : Read110) (NT : ℕ) (r : Row110) (d : P) : Bool :=
  let j := r.next (slot110 d)
  let s := D j
  decide (j<NT) && matches110 r s d &&
    decide ((s.x:ℤ)≤(r.x:ℤ)+d.1 ∧ (s.y:ℤ)=(r.y:ℤ)+d.2 ∧ s.rank<r.rank)

def checkTail111 (D : Read110) (NT i : ℕ) : Bool :=
  let r := D i
  let xs := allows110 1 r.y r
  decide (0<r.rank ∧ r.rank≤26) &&
  geomWhite110 r.w r.q zero110 r.u r.v &&
  fit110 (-5) 7 r.u && fit110 (-5) 7 r.v &&
  floors110 r.x r.y r.u && floors110 r.x r.y r.v &&
  live110 r xs && xs.all (checkTailEdge111 D NT r)

-- A separate theorem uses the actual board n; N counts table records.
theorem tails111 (T : Read110) (N : ℕ)
    (pack : ∀ j<N, checkTail111 T N j=true) (n : ℕ) :
    ∀ k : ℕ, ∀ {j : ℕ} {x y : ℤ}, j<N → (T j).rank=k →
      (T j).x≤x → (T j).y=y →
      x+(k:ℤ)+7<n → y+(k:ℤ)+7<n →
      Win n k (shift110 x y (T j).w) (shift110 x y (T j).q) (x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j x y jN rk lo yy xf yf
    have spec := pack j jN
    change checkTail111 T N j=true at spec
    simp only [checkTail111,Bool.and_eq_true,decide_eq_true_eq] at spec
    let r := T j
    change r.rank=k at rk
    rcases spec with ⟨⟨⟨⟨⟨⟨⟨goodrank,step⟩,bu⟩,bv⟩,fu⟩,fv⟩,live⟩,children⟩
    change r.x ≤ x at lo
    change r.y = y at yy
    have pos : 0<k := by dsimp [r] at *;omega
    have U : OnBoard n (shift110 x y r.u) := by
      have hr := of_decide_eq_true bu
      have hf := of_decide_eq_true fu
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have V : OnBoard n (shift110 x y r.v) := by
      have hr := of_decide_eq_true bv
      have hf := of_decide_eq_true fv
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have rule {d : P} (m : d∈allows110 1 y r) :=
      List.all_eq_true.mp children d (by simpa only [←yy] using m)
    have left (d : P) (m : d∈allows110 1 y r) : 0≤x+d.1 := by
      have e := rule m
      simp only [checkTailEdge111,Bool.and_eq_true,decide_eq_true_eq] at e
      have h := e.2.1
      dsimp [r] at *;omega
    have menu (d : P) := tailMenu110 (n:=n) (r:=r) (by dsimp [r] at *;omega) left (d:=d)
    cases k with
    | zero => omega
    | succ k =>
      have startB : shift110 x y zero110=(x,y) := by simp [shift110,zero110]
      change Win n (k+1) (shift110 x y r.w) (shift110 x y r.q) (x,y)
      rw [← startB]
      refine ⟨_,_,whiteShift110 U V step,?_,?_⟩
      · have h : live110 r (allows110 1 y r)=true := by simpa only [←yy] using live
        simp only [live110,Bool.or_eq_true,Bool.not_eq_true'] at h
        rcases h with check|nonempty
        · exact Or.inl (attackShift110.mp check)
        · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using nonempty)
          exact Or.inr ⟨shift110 x y z,(menu z).1 mem⟩
      · intro d0 hm
        obtain ⟨d,rfl⟩ := unshift110 x y d0
        have m := (menu d).2 hm
        have e := rule m
        simp only [checkTailEdge111,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨pass,nc,ww,qq⟩,gx,gy,cash⟩ := e
        let l := r.next (slot110 d)
        change l<N at pass
        change (T l).x≤(r.x:ℤ)+d.1 at gx
        change (T l).y=(r.y:ℤ)+d.2 at gy
        change (T l).rank<r.rank at cash
        have lips := neighborBounds110 m
        refine ⟨fun eq => nc (shiftInj110.mp eq),?_⟩
        have a := ih (T l).rank (by dsimp [l,r] at *;omega) pass rfl (x:=x+d.1) (y:=y+d.2)
          (by change (T l).x≤x+d.1; dsimp [l,r] at *;omega) (by change (T l).y=y+d.2; dsimp [l,r] at *;omega)
          (by change x+d.1+((T l).rank:ℤ)+7<n; dsimp [l,r] at *; omega)
          (by change y+d.2+((T l).rank:ℤ)+7<n; dsimp [l,r] at *; omega)
        change (T l).w=minus110 r.u d at ww
        change (T l).q=minus110 r.v d at qq
        rw [ww,qq,linkShift110,linkShift110] at a
        have B : (x+d.1,y+d.2)=shift110 x y d := rfl
        rw [B] at a
        exact liftBudget a (by dsimp [l,r] at *;omega)

#print axioms tails111
end OMA.S_oeis_a225551.SolUpper111
