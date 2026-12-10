import U111Tail

namespace OMA.S_oeis_a225551.NearWestFifth
open SolUpper110 SolUpper111 KnightRun
open EdgeBridge (atk near)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

abbrev TailPadRead5 := ℕ → ℕ × ℕ

def tailPadFitAxis5 (p : ℕ×ℕ) (r : Row110) : Prop :=
  1≤p.1 ∧ 1≤p.2 ∧ r.u.1≤(p.1:ℤ) ∧ r.v.1≤(p.1:ℤ) ∧
    r.u.2≤(p.2:ℤ) ∧ r.v.2≤(p.2:ℤ)

instance (p : ℕ×ℕ) (r : Row110) : Decidable (tailPadFitAxis5 p r) := by
  unfold tailPadFitAxis5
  infer_instance

def tailPadEdgeAxis5 (P0 : TailPadRead5) (j l : ℕ) (d : P) : Prop :=
  ((P0 l).1:ℤ)+d.1≤((P0 j).1:ℤ) ∧ ((P0 l).2:ℤ)+d.2≤((P0 j).2:ℤ)

instance (P0 : TailPadRead5) (j l : ℕ) (d : P) : Decidable (tailPadEdgeAxis5 P0 j l d) := by
  unfold tailPadEdgeAxis5
  infer_instance

def tailPadCheckAxis5 (T : Read110) (P0 : TailPadRead5) (j : ℕ) : Bool :=
  let r := T j
  decide (tailPadFitAxis5 (P0 j) r) && (allows110 1 r.y r).all fun d =>
    decide (tailPadEdgeAxis5 P0 j (r.next (slot110 d)) d)

/-- Same moves and same complete Black menus as tails111; the upper
two borders now use a measured, independently checked padding recurrence.
The bounds in x and y are translated at every actual Black move. -/
theorem tailsSmallAxis5 (T : Read110) (P0 : TailPadRead5) (N : ℕ)
    (pack : ∀ j<N, checkTail111 T N j=true)
    (pads : ∀ j<N, tailPadCheckAxis5 T P0 j=true) (n : ℕ) :
    ∀ k : ℕ, ∀ {j : ℕ} {x y : ℤ}, j<N → (T j).rank=k →
      (T j).x≤x → (T j).y=y →
      x+((P0 j).1:ℤ)<n → y+((P0 j).2:ℤ)<n →
      Win n k (shift110 x y (T j).w) (shift110 x y (T j).q) (x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j x y jN rk lo yy xf yf
    have spec := pack j jN
    change checkTail111 T N j=true at spec
    simp only [checkTail111,Bool.and_eq_true,decide_eq_true_eq] at spec
    have p := pads j jN
    simp only [tailPadCheckAxis5,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨⟨e1,s1,ue,ve,us,vs⟩,edges⟩ := p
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
    have paid {d : P} (m : d∈allows110 1 y r) :=
      of_decide_eq_true (List.all_eq_true.mp edges d (by simpa only [←yy] using m))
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
        have pp := paid m
        change tailPadEdgeAxis5 P0 j l d at pp
        obtain ⟨e0,s0⟩ := pp
        have lips := neighborBounds110 m
        refine ⟨fun eq => nc (shiftInj110.mp eq),?_⟩
        have a := ih (T l).rank (by dsimp [l,r] at *;omega) pass rfl (x:=x+d.1) (y:=y+d.2)
          (by change (T l).x≤x+d.1; dsimp [l,r] at *;omega) (by change (T l).y=y+d.2; dsimp [l,r] at *;omega)
          (by dsimp [tailPadEdgeAxis5,l,r] at *;omega)
          (by dsimp [tailPadEdgeAxis5,l,r] at *;omega)
        change (T l).w=minus110 r.u d at ww
        change (T l).q=minus110 r.v d at qq
        rw [ww,qq,linkShift110,linkShift110] at a
        have B : (x+d.1,y+d.2)=shift110 x y d := rfl
        rw [B] at a
        exact liftBudget a (by dsimp [l,r] at *;omega)

#print axioms tailsSmallAxis5
end OMA.S_oeis_a225551.NearWestFifth
