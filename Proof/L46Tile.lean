import L46Clock

namespace OMA.S_oeis_a225551.SolLower46
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def Slot46 (p : P45) : Prop := -2≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1

structure Pair46 (q f g : P45) : Prop where
  atF : Slot46 f
  atG : Slot46 g
  between : KAdj f g
  freeF : ¬DefenseLine q f
  freeG : ¬DefenseLine q g

local macro "tileGeo46" : tactic =>
  `(tactic| (simp [Slot46,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

local macro "pick46" f:term "," g:term : tactic =>
  `(tactic| exact ⟨$f,$g,by tileGeo46,⟨by tileGeo46,by tileGeo46,by tileGeo46,by tileGeo46,by tileGeo46⟩⟩)

/-- One mixed-depth, one-sided tile. Offsets -2,-1 point away
from the surviving target; +1 is the sole point toward it. This
covers all new Queen rays, not only rays from a given old Queen. -/
theorem allOffsets46 {d : ℤ} {q : P45} (band : 0≤d ∧ d≤1)
    (onQ : 0≤q.2) (neq : q≠(0,d)) (distant : ¬KAdj q (0,d)) :
    ∃ f g, KAdj (0,d) f ∧ Pair46 q f g := by
  by_cases low : q.2≤1
  · have x : q.1≤ -2 ∨ 2≤q.1 := by tileGeo46
    rcases x with left|right
    · by_cases row : q.2=0
      · pick46 (1,1), (0,1)
      · pick46 (1,0), (0,0)
    · by_cases row : q.2=0
      · pick46 (-1,1), (-2,1)
      · pick46 (-1,0), (-2,0)
  by_cases l : ¬DefenseLine q (-1,0) ∧ ¬DefenseLine q (-1,1)
  · exact ⟨(-1,0),(-1,1),by tileGeo46,⟨by tileGeo46,by tileGeo46,by tileGeo46,l.1,l.2⟩⟩
  by_cases r : ¬DefenseLine q (1,0) ∧ ¬DefenseLine q (1,1)
  · exact ⟨(1,0),(1,1),by tileGeo46,⟨by tileGeo46,by tileGeo46,by tileGeo46,r.1,r.2⟩⟩
  have five : (q.1= -1 ∧ q.2=2) ∨ (q.1= -1 ∧ q.2=3) ∨
      (q.1=0 ∧ q.2=2) ∨ (q.1=1 ∧ q.2=2) ∨ (q.1=1 ∧ q.2=3) := by tileGeo46
  rcases five with h|h|h|h|h
  · pick46 (1,1), (0,0)
  · pick46 (1,0), (0,0)
  · pick46 (-1,0), (-2,1)
  · pick46 (-1,1), (-2,0)
  · pick46 (-1,0), (-2,1)

/-- The centered three-column proposal fails already on the true
edge facing the Queen two ranks above. This rejects a proposed
pair, not the defender; the away-side fourth column fixes it. -/
theorem centeredFails46 {f g : P45} (hop : KAdj (0,0) f)
    (p : Pair46 (0,2) f g) (center : -1≤g.1) : False := by
  have f0 := p.atF
  have g0 := p.atG
  have a := p.between
  have x := p.freeF
  have y := p.freeG
  clear p
  tileGeo46

/-- One ordinary layer per Queen is sharp for this rail certificate.
At depth zero the reply itself must move toward the target; at
depth one a seat at offset zero cannot have a nonpositive partner. -/
theorem noZeroLayer46 {d : ℤ} {f g : P45} (_band : 0≤d ∧ d≤1)
    (hop : KAdj (0,d) f) (p : Pair46 (-2,1) f g)
    (stayF : f.1≤0) (stayG : g.1≤0) : False := by
  have f0 := p.atF
  have g0 := p.atG
  have a := p.between
  have x := p.freeF
  have y := p.freeG
  clear p
  tileGeo46

def shift46 (x : ℤ) (p : P45) : P45 := (x+p.1,p.2)
def local46 (x : ℤ) (p : P45) : P45 := (p.1-x,p.2)

@[simp] theorem shiftLocal46 (x : ℤ) (p : P45) : shift46 x (local46 x p)=p := by
  simp [shift46,local46,Prod.ext_iff]

@[simp] theorem localShift46 (x : ℤ) (p : P45) : local46 x (shift46 x p)=p := by
  simp [shift46,local46,Prod.ext_iff]

theorem shiftAdj46 (x : ℤ) (p q : P45) : KAdj (shift46 x p) (shift46 x q) ↔ KAdj p q := by
  simp [shift46,KAdj,Prod.ext_iff,abs_le]

theorem shiftLine46 (x : ℤ) (p q : P45) :
    DefenseLine (shift46 x p) (shift46 x q) ↔ DefenseLine p q := by
  simp [shift46,DefenseLine] <;> omega

theorem nearQueen46 {w q b : P45} (a : KAdj q b) : Attacked w q b := by
  let dir : P45 := (b.1-q.1,b.2-q.2)
  have h : dir∈dirs := by
    simp [dir,dirs,KAdj,Prod.ext_iff,abs_le] at a ⊢
    omega
  refine ⟨dir,h,1,by decide,?_ ,?_⟩
  · simp [dir,Prod.ext_iff]
  · intro j j0 j1
    omega

#print axioms allOffsets46
#print axioms centeredFails46
#print axioms noZeroLayer46
#print axioms nearQueen46
end OMA.S_oeis_a225551.SolLower46
