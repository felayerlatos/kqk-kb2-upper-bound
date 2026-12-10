import U105Ports
import U105WestArc
import U105WestBand

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper104
set_option maxHeartbeats 7500000
set_option linter.unnecessarySeqFocus false

/-- At the common north handoff (with real North reflected to rank zero),
this disjunction contains only independently checked receivers. -/
def closedAt105 (s i x y : ℤ) : Prop :=
  y=0 ∨ x=0 ∨ centreMenu105 (x-s) (y-s) (i-x) ∨
  (y=s-1 ∧ 9≤x ∧ x≤s-3) ∨ (y=s-2 ∧ 9≤x ∧ x≤s-4)

theorem knownReceivers105 {t : ℕ} (large : 16≤t)
    {i x y : ℤ} (wo : OnBoard (board98 t) (i,(t:ℤ)-1))
    (near : |i-x|≤1) (sq : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y)
    (closed : closedAt105 ((t:ℤ)-2) i x y) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have geometry : 14≤s ∧ (board98 t:ℤ)=2*s+3 := by dsimp [s,board98];omega
  rcases sq with ⟨bo,cx,cy,_⟩
  rcases closed with rfl|rfl|cm|⟨eq,range⟩|⟨eq,range⟩
  · exact northEdge105 large wo near ⟨bo.1,by omega⟩
  · have wk : 0≤i ∧ i≤1 := by simp [abs_le] at near;exact ⟨wo.1,near.2⟩
    exact westEdge105 large wk ⟨bo.2.2.1,by omega⟩
  · have result := centreReceivers105 (s:=s) (X:=x-s) (Y:=y-s) (d:=i-x)
      geometry.1 geometry.2 cm
    convert result using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · subst y
    have lag : -1≤i-x ∧ i-x≤1 := by simpa only [abs_le] using near
    have result := westContact105 (s:=s) (x:=x) (d:=i-x) geometry range lag
    convert result using 1 <;> simp [s,Prod.ext_iff] <;> omega

  · subst y
    have lag : -1≤i-x ∧ i-x≤1 := by simpa only [abs_le] using near
    have result := westBand105 (s:=s) (x:=x) (d:=i-x) geometry range lag
    convert result using 1 <;> simp [s,Prod.ext_iff] <;> omega

/-- Explicit missing premise for this particular strategy, not a
claim that the open (first-White-move) root reply is proved. -/
def openNorthReceiver105 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
    sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y →
    ¬ closedAt105 ((t:ℤ)-2) i x y →
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y)

theorem northWithResidual105 {t : ℕ} (large : 16≤t) (tail : openNorthReceiver105 t)
    {d : ℤ} (entry : d=-1 ∨ d=-2) :
    Win (board98 t) (3*t-6) (1,1) (at98 t (1,0)) (at98 t (d,1)) := by
  refine northApproach105 large (fun i x y a b c=>?_) entry
  by_cases closed : closedAt105 ((t:ℤ)-2) i x y
  · exact knownReceivers105 large a b c closed
  · exact tail i x y a b c closed

theorem rootLeftWithResidual105 {t : ℕ} (large : 16≤t) (tail : openNorthReceiver105 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) :=
  leftRootIfNorth104 large (fun _ offset=>northWithResidual105 large tail offset)

#print axioms knownReceivers105
#print axioms northWithResidual105
#print axioms rootLeftWithResidual105
end OMA.S_oeis_a225551.SolUpper105
