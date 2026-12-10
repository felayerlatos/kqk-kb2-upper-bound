import L42March
import L15Band

namespace OMA.S_oeis_a225551.SolLower43
open KnightRun Shared SolLower1 SolLower15 SolLower41 SolLower42
open private apart41 from L41Rebate
open private holdDepth41 from L41Rhythm
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Until the southwest gate is crossed, use the other coordinate
for each of the two northeast mate sides. At the first crossing its
value is at most the true approach distance for that SAME side. -/
def returnDist43 (n : ℕ) (C : ℤ) (s : Side42) (w : P41) : ℤ :=
  match s with
  | .east => (n:ℤ)-1+w.2-C-2
  | .north => (n:ℤ)-1+w.1-C-2
  | .west => w.1
  | .south => w.2

def Return43 (n k : ℕ) (C f : ℤ) (w b : P41) : Prop :=
  ∀ s, Eligible42 n k w b s → f≤returnDist43 n C s w

theorem returnAtCross43 {n k : ℕ} {C f : ℤ} {w b : P41}
    (cross : diag w≤C+2) (h : Return43 n k C f w b) :
    Approach42 n k f w b := by
  intro s can
  have bound := h s can
  cases s <;> simp [returnDist43,sideDist42,diag] at bound cross ⊢ <;> omega

theorem afterReturnKing43 {n k : ℕ} {C f : ℤ} {w q b U B : P41}
    (old : Return43 n (k+1) C f w b) (km : KAdj w U)
    (m : WMove n w q b U q) (reply : BMove n U q b B) :
    Return43 n k C (f-1) U B := by
  intro s can
  have bound := old s (eligibleBack42 m reply can)
  cases s <;> simp [returnDist43,KAdj,abs_le] at km bound ⊢ <;> omega

theorem afterReturnQueen43 {n k : ℕ} {C f : ℤ} {w q b Q B : P41}
    (old : Return43 n (k+1) C f w b)
    (m : WMove n w q b w Q) (reply : BMove n w Q b B) :
    Return43 n k C f w B :=
  fun s can => old s (eligibleBack42 m reply can)

/-- In the band keep depth during King rounds and spend only
one layer per Queen round. At a King exit, first select ONE actual
refuge reply, then use both the return clock and the depth of
that reply in the old directional suffix. -/
theorem gateBudget43 {n k : ℕ} {C e f m : ℤ} {w q b : P41}
    (nn : 5≤n) (nonneg : 0≤m) (pair : DiagPair n m C q b)
    (gap : C+3≤diag w) (ap : Approach42 n k e w b) (ret : Return43 n k C f w b)
    (st : Start n w q b) (win : Win n k w q b) :
    e+m-2≤(k:ℤ) ∨ 2*f+m-7≤2*(k:ℤ) := by
  induction k generalizing e f m w q b with
  | zero => exact False.elim win
  | succ k ih =>
    by_cases thin : m≤1
    · have finish := approachEnd42 (by omega) st ap win
      exact Or.inl (by omega)
    obtain ⟨U,Q,v,_,all⟩ := win
    rcases v with king|queen
    · have same := king.1; subst Q
      have mv : WMove n w q b U q := Or.inl king
      have adj := king.2.2.1
      by_cases stay : C+3≤diag U
      · obtain ⟨B,r,noc,next⟩ := diagWalk nonneg stay pair
        have tail := (all B r).2
        have ans := ih nonneg next stay (afterKingApproach42 ap mv r)
          (afterReturnKing43 ret adj mv r) (stepStart st mv r noc) tail
        rcases ans with a|a
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have room := diagRoom pair
      have deep := pair.choose_spec.1.1
      obtain ⟨B,r,ok⟩ := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
        (n:=n) (m:=m-2) (w:=U) (q:=q) (b:=b) k (by omega) (by omega)
        (by simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using deep)
        st.2.2.2.2.1 (apart41 king.2.2.2.2.1 king.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := all B r
      have new := afterReturnKing43 ret adj mv r
      have a := returnAtCross43 (by omega : diag U≤C+2) new
      have depth := holdDepth41 (ok.resolve_left noc)
      have bill := directionalInterior42 nn (by omega : 2*(m-2)+2≤(n:ℤ)) a depth
        (stepStart st mv r noc) tail
      exact Or.inr (by omega)
    · have same := queen.1; subst U
      have mv : WMove n w q b w Q := Or.inr queen
      obtain ⟨B,r,ans⟩ := diagQueen (by omega : 1≤m) pair gap queen.2.1 queen.2.2.2.1
      obtain ⟨noc,tail⟩ := all B r
      have next := (ans.resolve_left noc).2
      have h := ih (by omega : 0≤m-1) next gap (afterQueenApproach42 ap mv r)
        (afterReturnQueen43 ret mv r) (stepStart st mv r noc) tail
      rcases h with a|a
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

/-- In an earlier phase the value of the added clock must be bought
from actual diagonal separation, not from the number of King moves. -/
theorem twoEdgeBudget43 {n k : ℕ} {C e m x : ℤ} {w q b : P41}
    (nn : 5≤n) (nonneg : 0≤m) (pair : DiagPair n m C q b)
    (gap : C+3≤diag w) (useGap : x≤diag w-C-2)
    (ap : Approach42 n k e w b)
    (other : ∀ s, Eligible42 n k w b s → s≠.east → s≠.north → e+x≤sideDist42 n s w)
    (st : Start n w q b) (win : Win n k w q b) :
    e+m-2≤(k:ℤ) ∨ 2*e+m+2*x-7≤2*(k:ℤ) := by
  have ret : Return43 n k C (e+x) w b := by
    intro s can
    have ew := ap s can
    cases s
    · simpa [returnDist43,sideDist42] using other .west can (by decide) (by decide)
    · simp [returnDist43,sideDist42,diag] at useGap ew ⊢ <;> omega
    · simpa [returnDist43,sideDist42] using other .south can (by decide) (by decide)
    · simp [returnDist43,sideDist42,diag] at useGap ew ⊢ <;> omega
  rcases gateBudget43 nn nonneg pair gap ap ret st win with d|d
  · exact Or.inl d
  · exact Or.inr (by omega)

#check twoEdgeBudget43
#print axioms returnAtCross43
#print axioms gateBudget43
#print axioms twoEdgeBudget43
end OMA.S_oeis_a225551.SolLower43
