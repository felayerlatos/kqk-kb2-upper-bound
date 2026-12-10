import L76Root

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower71 SolLower74 SolLower75
open private legalOff57 from L57Vane
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev diagQueen76 (l : ℕ) (a : ℤ) := atL74 l (a+1,a)
abbrev diagFirst76 (l : ℕ) := atL74 l (1,1)
abbrev diagShelf76 := square74 (-1) 1

local macro "d76" : tactic =>
  `(tactic| (simp [diagQueen76,diagFirst76,atL74,add45,OnBoard,DefenseLine,close57,Cap38,
    pairPoint74,KAdj,abs_le,Prod.ext_iff,sideDist42,plus75,freshBook76,uf71] at * <;> omega))

/-- The full old shelf always hits this ray. Away from the
near intersection, one different 2×2 on just the second
quiet seat gives the same true depth. -/
theorem diagPair76 {l : ℕ} {a : ℤ} (big : 9≤l) (far : a≤ -3 ∨ 3≤a) :
    OneHotPair76 l (diagQueen76 l a) (diagFirst76 l) (inwardPartner76 l) := by
  have geom := reserveCertified69 (by decide : reserveCheck69 (4,3) diagShelf76=true)
  have shape : Static61 (a+1,a) diagShelf76 := by
    refine ⟨?_,geom.2⟩
    intro p hp
    simp [diagShelf76,square74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> d76
  have fit (p : P45) (hp : p∈diagShelf76) :
      floors45 (2*l+1) (plus75 (freshBook76 l) 3) (atL74 l p) := by
    simp [diagShelf76,square74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> d76
  refine ⟨by d76,by d76,by d76,by d76,by d76,by d76,by d76,?_⟩
  intro k w
  exact keepTranslated71 (by intro s; d76) shape fit (by decide)

theorem diagSlide76 {l : ℕ} {a : ℤ} (far : a≤ -3 ∨ 3≤a) (lo : -(l:ℤ)≤a) (hi : a+1≤l) :
    WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) (diagQueen76 l a) := by
  rcases far with f|f
  · refine Or.inr ⟨rfl,by d76,by d76,by d76,(-1,-1),by decide,(2-a).toNat,by omega,by d76,?_⟩
    intro j _ _ hit
    rcases hit with hit|hit <;> d76
  · refine Or.inr ⟨rfl,by d76,by d76,by d76,(1,1),by decide,(a-2).toNat,by omega,by d76,?_⟩
    intro j _ _ hit
    rcases hit with hit|hit <;> d76

theorem diagReply76 {l : ℕ} {a : ℤ} (big : 9≤l) (far : a≤ -3 ∨ 3≤a) :
    BMove (2*l+1) (0,0) (diagQueen76 l a) (qSeed74 l) (diagFirst76 l) ∧
      diagFirst76 l≠diagQueen76 l a := legalOff57 (by d76) (by d76) (by d76) (diagPair76 big far).offA

theorem diagBill76 {l k : ℕ} {a : ℤ} (big : 9≤l) (far : a≤ -3 ∨ 3≤a)
    (lo : -(l:ℤ)≤a) (hi : a+1≤l) (win : Win (2*l+1) k (0,0) (diagQueen76 l a) (diagFirst76 l)) :
    3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) := by
  have r := diagReply76 big far
  exact billAfterPair76 big (rootSecondPath76 big (diagSlide76 far lo hi) r.1 r.2) (diagPair76 big far) win

theorem clearCoords76 {l : ℕ} {u v : ℤ} :
    ClearSix76 l (atL74 l (u,v)) ↔
      (u≤ -2 ∨ 2≤u) ∧ (v≤ -2 ∨ 2≤v) ∧
      (u+v≤ -2 ∨ 2≤u+v) ∧ (u-v≤ -3 ∨ u=v ∨ 3≤u-v) := by
  constructor
  · intro h
    have a := h (-1,0) (by decide)
    have b := h (-1,1) (by decide)
    have c := h (0,-1) (by decide)
    have d := h (0,1) (by decide)
    have e := h (1,-1) (by decide)
    have f := h (1,0) (by decide)
    d76
  · intro h p hp
    simp [inwardShelf75] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> d76

/-- Exact geometric coverage of the first shelf on all four
Queen rays through the named first landing square. Legality and
board membership of the actual White move are checked separately. -/
theorem clearRay76 {l : ℕ} {u v : ℤ}
    (ray : u=3 ∨ v=2 ∨ u-v=1 ∨ u+v=5) :
    ClearSix76 l (atL74 l (u,v)) ↔
      (v=2 ∧ (u≤ -4 ∨ u=2 ∨ 5≤u)) ∨
      (u=3 ∧ (v≤ -5 ∨ v=3 ∨ 6≤v)) ∨
      (u+v=5 ∧ (u≤ -2 ∨ 7≤u)) := by
  rw [clearCoords76]
  omega

#print axioms diagPair76
#print axioms diagSlide76
#print axioms diagReply76
#print axioms diagBill76
#print axioms clearCoords76
#print axioms clearRay76
end OMA.S_oeis_a225551.SolLower76
