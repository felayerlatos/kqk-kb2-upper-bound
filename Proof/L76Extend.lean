import L76Root

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower74 SolLower75
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev northQueen76 (l : ℕ) (a : ℤ) : P45 := atL74 l (3,a)

local macro "ray76" : tactic =>
  `(tactic| (simp [northQueen76,atL74,add45,OnBoard,DefenseLine,
    Prod.ext_iff,abs_le] at * <;> omega))

/-- A growing family: after the named first move and Black
reply, these are unobstructed Queen moves on the same file. -/
theorem northSlide76 {l : ℕ} {a : ℤ} (low : 6≤a) (hi : a≤l) :
    WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) (northQueen76 l a) := by
  refine Or.inr ⟨rfl,by ray76,by ray76,by ray76,(0,1),by decide,(a-2).toNat,by omega,by ray76,?_⟩
  intro j _ _ hit
  rcases hit with hit|hit <;> ray76

theorem northClear76 {l : ℕ} {a : ℤ} (low : 6≤a) : ClearSix76 l (northQueen76 l a) := by
  intro p hp
  simp [inwardShelf75] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> ray76

theorem northBill76 {l k : ℕ} {a : ℤ} (big : 9≤l) (low : 6≤a) (hi : a≤l)
    (win : Win (2*l+1) k (0,0) (northQueen76 l a) (inwardSeat75 l)) :
    3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) :=
  clearSecond76 big (northSlide76 low hi) (northClear76 low) win

/-- The new constraints alone do not increase the lower67
unconditional clock. This is an arithmetic obstruction, not a
claim that the data are realised by a legal winning strategy.

J,Z,P,k refer to the whole post-crossing window. Books after
the two uncharged turns start at m'=L-6 with Z'=Z-2. One face
can be thin with R=2, a second holding the remaining 1 unit. -/
theorem scalarLimit76 (r : ℤ) (big : 12≤r) :
    let L := 4*r
    let T := 10*r-3
    let j0 := 4*r-1
    let J := 2*r-6
    let Z := 2*r-1
    let P := 2*r-6
    let k := 2*r+3
    let m' := L-6
    let e := 2*L-3-j0
    let C := 4*P-3*Z
    4*T=5*(2*L+1)-17 ∧ T=2+j0+J+Z+k ∧ L-1≤j0 ∧
    0≤P ∧ 1≤k ∧ P≤J ∧ P+2≤Z ∧ J+k=e-1 ∧
    m'-(Z-2+P+2)=1 ∧ 2*2≤(Z-2)-P+1 ∧ 2+1≤(Z-2)-P ∧
    8*L-15=3*T+P ∧ 38*L-66=15*T+C ∧ C=2*r-21 ∧ 0<C := by
  dsimp
  omega

#print axioms northSlide76
#print axioms northClear76
#print axioms northBill76
#print axioms scalarLimit76
end OMA.S_oeis_a225551.SolLower76
