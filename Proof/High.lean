import RunLib
namespace OMA.S_oeis_a225551.StraightTurn
open KnightRun

private theorem up_file {i h c q y : ℤ} (off : i≠c) (above : q < y) :
    Attacked (i,h) (c,q) (c,y) := by
  refine ⟨(0,1),by decide,(y-q).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
  intro k _ _;simp [Prod.ext_iff];omega

private theorem nw {i h c q x y : ℤ} (dx : x < c) (dy : c-x=y-q) (guard : y < h) :
    Attacked (i,h) (c,q) (x,y) := by
  refine ⟨(-1,1),by decide,(c-x).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
  intro k _ less;simp [Prod.ext_iff];omega

private theorem line_west {i h c r x : ℤ} (hi : r < h) (lt : x < c) :
    Attacked (i,h) (c,r) (x,r) := by
  exact ⟨(-1,0),by decide,(c-x).toNat,by omega,by simp [Prod.ext_iff];omega,
    by intro k _ _;simp [Prod.ext_iff];omega⟩

theorem turn_one {n : ℕ} {c r x y : ℤ} :
    BMove n (c-1,r+2) (c,r-2) (c-1,r) (x,y) ↔ OnBoard n (x,y) ∧ x=c-2 ∧ y=r-1 := by
  constructor
  · rintro ⟨on,st,_,king,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st king
    have miss := safe.resolve_left (by simp [Prod.ext_iff];omega)
    have fx : x≠c := by rintro rfl;exact miss (up_file (by omega) (by omega))
    have dg : c-x≠y-(r-2) := fun eq => miss (nw (by omega) eq (by omega))
    exact ⟨on,by omega⟩
  · rintro ⟨on,rfl,rfl⟩
    refine ⟨on,by simp [KAdj,Prod.ext_iff],by simp [Prod.ext_iff],
      by simp [KAdj,Prod.ext_iff,abs_le],Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

theorem turn_two {n : ℕ} {c r x y : ℤ} :
    BMove n (c-2,r+1) (c,r-2) (c-2,r-1) (x,y) ↔ OnBoard n (x,y) ∧ x=c-3 ∧ y=r-1 := by
  constructor
  · rintro ⟨on,st,_,king,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st king
    have miss := safe.resolve_left (by simp [Prod.ext_iff];omega)
    have gy : y≠r-2 := by rintro rfl; exact miss (line_west (by omega) (by omega))
    have dg : c-x≠y-(r-2) := fun eq => miss (nw (by omega) eq (by omega))
    exact ⟨on,by omega⟩
  · rintro ⟨on,rfl,rfl⟩
    refine ⟨on,by simp [KAdj,Prod.ext_iff],by simp [Prod.ext_iff],
      by simp [KAdj,Prod.ext_iff,abs_le],Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

/-- On the high turn two king steps have exactly one answer apiece. The queen
then changes both coordinates in one legal, protected move. Both continuations
are in a southwest rectangle two files narrower with its entire clock. -/
theorem high_return {n k : ℕ} {c r : ℤ} (room : 4 ≤ c ∧ c < n ∧ 3 ≤ r ∧ r+2 < n)
    (done : ∀ x y : ℤ, ((x=c-4 ∧ y=r-1) ∨ (x=c-3 ∧ y=r-2)) →
      Win n k (c-2,r+1) (c-2,r) (x,y)) :
    Win n (k+3) (c,r+2) (c,r-2) (c-1,r) := by
  have w1 : WMove n (c,r+2) (c,r-2) (c-1,r) (c-1,r+2) (c,r-2) := by
    left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [KAdj,OnBoard,Prod.ext_iff] <;> omega
  have w2 : WMove n (c-1,r+2) (c,r-2) (c-2,r-1) (c-2,r+1) (c,r-2) := by
    left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [KAdj,OnBoard,Prod.ext_iff] <;> omega
  have q3 : WMove n (c-2,r+1) (c,r-2) (c-3,r-1) (c-2,r+1) (c-2,r) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],?_⟩
    exact ⟨(-1,1),by decide,2,by decide,by simp [Prod.ext_iff];omega,
      by intro l lo hi;simp [Prod.ext_iff];omega⟩
  have live1 : BMove n (c-1,r+2) (c,r-2) (c-1,r) (c-2,r-1) :=
    turn_one.2 ⟨by simp [OnBoard];omega,rfl,rfl⟩
  have live2 : BMove n (c-2,r+1) (c,r-2) (c-2,r-1) (c-3,r-1) :=
    turn_two.2 ⟨by simp [OnBoard];omega,rfl,rfl⟩
  refine ⟨_,_,w1,Or.inr ⟨_,live1⟩,?_⟩
  rintro ⟨x,y⟩ m;obtain ⟨_,rfl,rfl⟩ := turn_one.1 m
  refine ⟨by simp [Prod.ext_iff],_,_,w2,Or.inr ⟨_,live2⟩,?_⟩
  rintro ⟨x,y⟩ m;obtain ⟨_,rfl,rfl⟩ := turn_two.1 m
  refine ⟨by simp [Prod.ext_iff],_,_,q3,?_,?_⟩
  · left;exact southDiag (Or.inr (by simp)) (by omega) (by omega)
  · rintro ⟨x,y⟩ m
    obtain ⟨_,st,_,guard,safe⟩ := m
    have nc : (x,y)≠(c-2,r) := by
      intro e;rw [e] at guard;apply guard;simp [KAdj,Prod.ext_iff]
    have miss := safe.resolve_left nc
    simp [Prod.ext_iff] at nc
    simp [KAdj,Prod.ext_iff,abs_le] at st
    have fx : x≠c-2 := by rintro rfl;exact miss (southFile (Or.inr (by simp)) (by omega))
    have fy : y≠r := by rintro rfl;exact miss (line_west (by omega) (by omega))
    have dg : c-2-x≠r-y := fun e => miss (southDiag (Or.inr (by simp)) (by omega) e)
    exact ⟨by simp [Prod.ext_iff];omega,done x y (by omega)⟩

#print axioms high_return
end OMA.S_oeis_a225551.StraightTurn
