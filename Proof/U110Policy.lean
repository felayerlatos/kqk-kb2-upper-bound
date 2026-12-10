import U110Cut

namespace OMA.S_oeis_a225551.SolUpper110
open EdgeBridge (atk near neighbor_ok neighbors)
open KnightRun
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

def zero110 : P := (0,0)
def transpose110 (p : P) : P := (p.2,p.1)
def slot110 (p : P) : ℕ := (p.1+1).toNat*3+(p.2+1).toNat

structure Row110 where
  x : ℕ
  y : ℕ
  rank : ℕ
  w : P
  q : P
  u : P
  v : P
  next : ℕ → ℕ
  north : ℕ
  west : ℕ

abbrev Read110 := ℕ → Row110

def allows110 (x y : ℤ) (r : Row110) :=
  menu110 x y r.u r.v zero110

def fit110 (L U : ℤ) (p : P) : Bool :=
  decide (L≤p.1 ∧ p.1≤U ∧ L≤p.2 ∧ p.2≤U)

def live110 (r : Row110) (xs : List P) :=
  atk r.u r.v zero110 || !xs.isEmpty

def matches110 (r s : Row110) (d : P) : Bool :=
  decide (d≠r.v ∧ s.w=minus110 r.u d ∧ s.q=minus110 r.v d)

def checkTailEdge110 (D : Read110) (NT : ℕ) (r : Row110) (d : P) : Bool :=
  let j := r.next (slot110 d)
  let s := D j
  decide (j<NT) && matches110 r s d &&
    decide ((s.x:ℤ)≤(r.x:ℤ)+d.1 ∧ (s.y:ℤ)=(r.y:ℤ)+d.2 ∧ s.rank<r.rank)

def checkTail110 (D : Read110) (NT i : ℕ) : Bool :=
  let r := D i
  let xs := allows110 1 r.y r
  decide (0<r.rank ∧ r.rank≤25) &&
  geomWhite110 r.w r.q zero110 r.u r.v &&
  fit110 (-4) 7 r.u && fit110 (-4) 7 r.v &&
  floors110 r.x r.y r.u && floors110 r.x r.y r.v &&
  live110 r xs && xs.all (checkTailEdge110 D NT r)

def checkDriftEdge110 (D : Read110) (ND : ℕ) (r : Row110) (d : P) : Bool :=
  let j := r.next (slot110 d)
  let s := D j
  decide (j<ND) && matches110 r s d &&
    decide (3+4*(d.1+d.2)+(s.rank:ℤ)≤(r.rank:ℤ))

def checkLink110 (T : Read110) (NT : ℕ) (r : Row110) (west : Bool) : Bool :=
  let j := if west then r.west else r.north
  let s := T j
  decide (j<NT ∧ s.x≤7 ∧ s.y=7 ∧ s.rank≤24 ∧
    3*s.rank≤68+r.rank ∧
    s.w=(if west then transpose110 r.w else r.w) ∧
    s.q=(if west then transpose110 r.q else r.q))

def checkDrift110 (D T : Read110) (ND NT i : ℕ) : Bool :=
  let r := D i
  let xs := allows110 1 1 r
  geomWhite110 r.w r.q zero110 r.u r.v &&
  fit110 (-3) 6 r.u && fit110 (-3) 6 r.v &&
  decide (!xs.isEmpty = true) && xs.all (checkDriftEdge110 D ND r) &&
  checkLink110 T NT r false && checkLink110 T NT r true

theorem neighborBounds110 {x y : ℤ} {r : Row110} {d : P} (h : d∈allows110 x y r) :
    -1≤d.1 ∧ d.1≤1 ∧ -1≤d.2 ∧ d.2≤1 := by
  have z := (List.mem_filter.mp h).1
  have t := neighbor_ok.mp z
  simp [near,zero110,abs_le] at t
  omega

theorem tailMenu110 {n : ℕ} {x y : ℤ} {r : Row110}
    (far : x+1<(n:ℤ) ∧ y+1<n)
    (left : ∀ d ∈ allows110 1 y r, 0≤x+d.1) {d : P} :
    d∈allows110 1 y r ↔ BMove n (shift110 x y r.u) (shift110 x y r.v)
      (shift110 x y zero110) (shift110 x y d) := by
  rw [←blackShift110 (by simpa [zero110] using far)]
  change d∈allows110 1 y r ↔ d∈allows110 x y r
  have lo {z : ℤ} (h : d∈allows110 z y r) :
      0≤z+d.1 ∧ 0≤y+d.2 := by
    have f := (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true] at f
    exact of_decide_eq_true f.1.1.1
  have sub {z Z : ℤ} (h : d∈allows110 z y r) (hd : 0≤Z+d.1) : d∈allows110 Z y r := by
    obtain ⟨inList,cond⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true] at cond
    exact List.mem_filter.mpr ⟨inList,by simp [floors110,hd,(lo h).2,cond.1.1.2,cond.1.2,cond.2]⟩
  exact ⟨fun h => sub h (left d h),fun h => sub h (by have b := neighborBounds110 h;omega)⟩

-- A separate theorem uses the actual board n; N counts table records.
theorem tails110 (T : Read110) (N : ℕ)
    (pack : ∀ j<N, checkTail110 T N j=true) (n : ℕ) :
    ∀ k : ℕ, ∀ {j : ℕ} {x y : ℤ}, j<N → (T j).rank=k →
      (T j).x≤x → (T j).y=y →
      x+(k:ℤ)+7<n → y+(k:ℤ)+7<n →
      Win n k (shift110 x y (T j).w) (shift110 x y (T j).q) (x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j x y jN rk lo yy xf yf
    have spec := pack j jN
    change checkTail110 T N j=true at spec
    simp only [checkTail110,Bool.and_eq_true,decide_eq_true_eq] at spec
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
      simp only [checkTailEdge110,Bool.and_eq_true,decide_eq_true_eq] at e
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
        simp only [checkTailEdge110,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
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

#print axioms tailMenu110
#print axioms tails110
end OMA.S_oeis_a225551.SolUpper110
