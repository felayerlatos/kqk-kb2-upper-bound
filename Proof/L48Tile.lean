import L47Fan
import L47Trap

namespace OMA.S_oeis_a225551.SolLower48
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower46 SolLower47
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def OpenPair48 (q : P45) (x y : ℤ) : Prop :=
  ¬DefenseLine q (x,y) ∧ ¬DefenseLine q (x,y+1)

def Column48 (q : P45) (x : ℤ) : Prop :=
  ∃ y : ℤ, -2≤y ∧ y≤1 ∧ OpenPair48 q x y

local macro "tileGeo48" : tactic =>
  `(tactic| (simp [KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

set_option maxHeartbeats 1500000 in
private theorem missesColumn48 {q : P45} {x : ℤ} (miss : ¬Column48 q x) :
    q.1=x ∨
      ((q.1=x-1 ∨ q.1=x+1) ∧ q.2=0) ∨
      ((q.1=x-2 ∨ q.1=x+2) ∧ -1≤q.2 ∧ q.2≤1) := by
  by_cases same : q.1=x
  · exact Or.inl same
  right
  have e (y : ℤ) (a : -2≤y) (b : y≤1) : ¬OpenPair48 q x y :=
    fun h => miss ⟨y,a,b,h⟩
  have a := e (-2) (by decide) (by decide)
  have b := e (-1) (by decide) (by decide)
  have c := e 0 (by decide) (by decide)
  have d := e 1 (by decide) (by decide)
  simp [OpenPair48,DefenseLine,same,not_and_or] at a b c d
  omega

structure Tile48 (q f g : P45) : Prop where
  first : KAdj (0,0) f
  same : f.1=g.1
  pair : KAdj f g
  band : -2≤g.2 ∧ g.2≤2
  freeF : ¬DefenseLine q f
  freeG : ¬DefenseLine q g

private theorem tileFromColumn48 {q : P45} {x : ℤ}
    (h : Column48 q x) (left : -1≤x) (right : x≤1) :
    ∃ f g : P45, Tile48 q f g ∧ f.1=x := by
  obtain ⟨y,a,b,p⟩ := h
  have row : y= -2 ∨ y= -1 ∨ y=0 ∨ y=1 := by omega
  rcases row with r|r|r|r <;> subst y
  · exact ⟨(x,-1),(x,-2),⟨by tileGeo48,rfl,by tileGeo48,by tileGeo48,p.2,p.1⟩,rfl⟩
  · exact ⟨(x,-1),(x,0),⟨by tileGeo48,rfl,by tileGeo48,by tileGeo48,p.1,p.2⟩,rfl⟩
  · exact ⟨(x,1),(x,0),⟨by tileGeo48,rfl,by tileGeo48,by tileGeo48,p.2,p.1⟩,rfl⟩
  · exact ⟨(x,1),(x,2),⟨by tileGeo48,rfl,by tileGeo48,by tileGeo48,p.1,p.2⟩,rfl⟩

/-- Same-column retile for every non-capturable Queen landing.
Only (-2,0) forces this construction to spend the +1 column;
that advance is on the Queen turn, not a King turn. -/
theorem lateralTile48 {q : P45} (neq : q≠(0,0)) (far : ¬KAdj q (0,0)) :
    ∃ f g, Tile48 q f g ∧ (f.1≤0 ∨ q=(-2,0)) := by
  by_cases l : Column48 q (-1)
  · obtain ⟨f,g,h,hx⟩ := tileFromColumn48 l (by decide) (by decide)
    exact ⟨f,g,h,Or.inl (by omega)⟩
  by_cases r : Column48 q 0
  · obtain ⟨f,g,h,hx⟩ := tileFromColumn48 r (by decide) (by decide)
    exact ⟨f,g,h,Or.inl (by omega)⟩
  have a := missesColumn48 l
  have b := missesColumn48 r
  have q0 : q=(-2,0) := by tileGeo48
  subst q
  exact ⟨(1,1),(1,2),⟨by tileGeo48,rfl,by tileGeo48,by tileGeo48,by simp [DefenseLine],by simp [DefenseLine]⟩,Or.inr rfl⟩

/-- Opposite ends of a close diagonal frame cannot always be
protected by two separate one-face replies. The two common-wedge
exceptions really remove every southwest King step. -/
theorem twoFaceWedge48 {q : P45} (off : ¬DefenseLine q (0,0)) :
    (∃ f : P45, KAdj (0,0) f ∧ f.1≤0 ∧ f.2≤0 ∧ ¬DefenseLine q f) ∨
       q=(-2,-1) ∨ q=(-1,-2) := by
  by_cases a : ¬DefenseLine q (-1,0)
  · exact Or.inl ⟨(-1,0),by tileGeo48,by tileGeo48,by tileGeo48,a⟩
  by_cases b : ¬DefenseLine q (0,-1)
  · exact Or.inl ⟨(0,-1),by tileGeo48,by tileGeo48,by tileGeo48,b⟩
  by_cases c : ¬DefenseLine q (-1,-1)
  · exact Or.inl ⟨(-1,-1),by tileGeo48,by tileGeo48,by tileGeo48,c⟩
  right
  tileGeo48

theorem bothWedgeLost48 {q f : P45} (q0 : q=(-2,-1) ∨ q=(-1,-2))
    (adj : KAdj (0,0) f) (x : f.1≤0) (y : f.2≤0) : DefenseLine q f := by
  rcases q0 with e|e <;> subst q <;> tileGeo48

#print axioms lateralTile48
#print axioms twoFaceWedge48
#print axioms bothWedgeLost48
end OMA.S_oeis_a225551.SolLower48
