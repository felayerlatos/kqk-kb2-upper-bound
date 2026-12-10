import RunLib
namespace OMA.S_oeis_a225551.StraightTurn
open KnightRun

/-- Safe southwest cells while the queen holds the two bounding rays. -/
def Cell (c r x y : ℤ) : Prop := 0 ≤ x ∧ x < c ∧ 0 ≤ y ∧ y < r ∧ c-x ≠ r-y

theorem cage_move {n : ℕ} {c r i h x y f g : ℤ} (hc : c < n) (hr : r < n)
    (high : r < h) (cell : Cell c r x y) :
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

theorem cage_live {c r x y : ℤ} (hc : 3 ≤ c) (hr : 3 ≤ r) (p : Cell c r x y) :
    ∃ f g, KAdj (x,y) (f,g) ∧ Cell c r f g := by
  unfold Cell at p ⊢
  by_cases down : 0 < x ∧ 0 < y
  · exact ⟨x-1,y-1,by simp [KAdj,Prod.ext_iff];omega,by omega⟩
  by_cases up : x+1 < c ∧ y+1 < r
  · exact ⟨x+1,y+1,by simp [KAdj,Prod.ext_iff],by omega⟩
  by_cases left : x=0
  · exact ⟨x,y-1,by simp [KAdj,Prod.ext_iff];omega,by omega⟩
  · exact ⟨x-1,y,by simp [KAdj,Prod.ext_iff];omega,by omega⟩

/-- The horizontal lag is at most one once the king has caught the file.
Before then the remaining distance to the physical left side is the clock. -/
theorem follow_cage {n tail : ℕ} {c r : ℤ} (cw : 3 ≤ c ∧ c < n) (rh : 3 ≤ r ∧ r+1 < n)
    (finish : ∀ (i x y : ℤ), 0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y →
      Win n tail (i,r+1) (c,r) (x,y)) (k : ℕ) (i h x y : ℤ)
    (wi : 0 ≤ i ∧ i < n) (wh : r+1 ≤ h ∧ h < n) (p : Cell c r x y)
    (vertical : h-(r+1) ≤ k) (horizontal : |i-x| ≤ 1 ∨ (x < i ∧ i ≤ (k:ℤ)+1)) :
    Win n (k+tail) (i,h) (c,r) (x,y) := by
  induction k generalizing i h x y with
  | zero =>
    have he : h=r+1 := by omega
    subst h
    apply liftBudget (finish i x y wi.1 wi.2 _ p) (by omega)
    unfold Cell at p;rw [abs_le] at *;omega
  | succ k ih =>
    by_cases ready : |i-x| ≤ 1 ∧ h=r+1
    · obtain ⟨hx,rfl⟩ := ready
      exact liftBudget (finish i x y wi.1 wi.2 hx p) (by omega)
    let I := if x+1 < i then i-1 else x
    let H := max (r+1) (h-1)
    have cp := p
    unfold Cell at cp
    have ahead : x ≤ i+1 := by simp only [abs_le] at horizontal;omega
    have ii : 0 ≤ I ∧ I < n ∧ |I-i| ≤ 1 := by
      by_cases far : x+1 < i <;> simp [I,far,abs_le] <;> omega
    have hh : r+1 ≤ H ∧ H < n ∧ |H-h| ≤ 1 ∧ H-(r+1) ≤ k := by simp only [H,abs_le];omega
    have moved : (i,h)≠(I,H) := by
      by_cases far : x+1 < i <;> simp [Prod.ext_iff,I,far,H] <;> simp only [abs_le] at ready <;> omega
    have leg : WMove n (i,h) (c,r) (x,y) (I,H) (c,r) := by
      left;refine ⟨rfl,by simp [OnBoard];omega,?_,by simp [Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
      exact ⟨moved,by rw [abs_sub_comm];exact ii.2.2,by rw [abs_sub_comm];exact hh.2.2.1⟩
    have spec := fun f g => @cage_move n c r I H x y f g cw.2 (by omega) (by omega) p
    obtain ⟨f,g,lg⟩ := cage_live cw.1 rh.1 p
    rw [Nat.succ_add]
    refine ⟨_,_,leg,Or.inr ⟨(f,g),(spec f g).2 lg⟩,?_⟩
    rintro ⟨a,b⟩ bm
    obtain ⟨adj,next⟩ := (spec a b).1 bm
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    refine ⟨by unfold Cell at next;simp [Prod.ext_iff];omega, ih I H a b ⟨ii.1,ii.2.1⟩
      ⟨hh.1,hh.2.1⟩ next hh.2.2.2 ?_⟩
    dsimp [I];split_ifs <;> simp_all only [abs_le] <;> omega

/-- Original straight turn. All the chase costs fit in c-1 white moves. -/
theorem straight_follow {n c r : ℕ} (hc : 3 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1) (room : c+3 < n)
    (finish : ∀ (i x y : ℤ), 0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y →
      Win n (c+r+1) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  have H := follow_cage (n:=n) (c:=(c:ℤ)) (r:=(r:ℤ)) (by omega) (by omega) finish (c-1)
    c ((c:ℤ)+3) ((c:ℤ)-2) ((r:ℤ)-1) (by omega) (by omega) (by unfold Cell;omega)
    (by omega) (Or.inr (by omega))
  convert H using 1; omega

#print axioms cage_move
#print axioms straight_follow
end OMA.S_oeis_a225551.StraightTurn
