import L42Guard

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower38 SolLower41
open private apart41 edgeMono41 face41 from L41Rebate
open private floorSoft41 from L41Surplus
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem reachEligible42 {n k : ℕ} {e m : ℤ} {w q b : P41}
    (nn : 5≤n) (size : 2*m+2≤(n:ℤ)) (nonneg : 0≤m)
    (a : Approach42 n k e w b) (st : Start n w q b)
    (held : Hold41 n m q k w b) (win : Win n k w q b) :
    2*e+m-3≤2*(k:ℤ) := by
  induction k generalizing e m w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases shallow : m≤1
    · have last := approachEnd42 (by omega) st a win
      omega
    obtain ⟨U,Q,mv,_,all⟩ := win
    rcases mv with km|qm
    · have eq := km.1; subst Q
      obtain ⟨f,rep,ans⟩ := held.2 U km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨nc,tail⟩ := all f rep
      have move : WMove n w q b U q := Or.inl km
      have low := ih size nonneg (afterKingApproach42 a move rep)
        (stepStart st move rep nc) (ans.resolve_left nc) tail
      omega
    · have eq := qm.1; subst U
      have gap := apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
      obtain ⟨f,rep,ans⟩ := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
        (n:=n) (w:=w) (b:=b) (q:=Q) (m:=m-2)
        k (by omega) (by omega) (by simpa using held.1) qm.2.2.2.1 gap
      obtain ⟨nc,tail⟩ := all f rep
      have move : WMove n w q b w Q := Or.inr qm
      have low := ih (by omega) (by omega) (afterQueenApproach42 a move rep)
        (stepStart st move rep nc) (ans.resolve_left nc) tail
      omega

/-- Capped depth charges with king distance measured only over still
eligible choices of the final edge. The same actual Black reply
carries the depth and the narrowed set of viable edges. -/
theorem directionalInterior42 {n k : ℕ} {e g : ℤ} {w q b : P41}
    (nn : 5≤n) (fit : 2*g+2≤(n:ℤ)) (a : Approach42 n k e w b)
    (deep : Edge n g b) (st : Start n w q b) (win : Win n k w q b) :
    2*e+g-5≤2*(k:ℤ) := by
  by_cases small : g≤1
  · have end_ := approachEnd42 (by omega) st a win
    omega
  have base : Edge n (g-2) b := edgeMono41 deep (by omega)
  have hold : Hold41 n (g-2) q k w b := by
    cases k with
    | zero => exact base
    | succ k =>
      refine ⟨base,?_⟩
      intro U _ _ gap
      exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo k (by omega) (by omega)
        (by simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using deep)
        st.2.2.2.2.1 gap
  have h := reachEligible42 nn (by omega) (by omega) a st hold win
  omega

/-- The distinction between extra support distance and extra black
depth is local to the one guarded exit, hence can safely be added. -/
theorem exitBill42 {n H R T : ℕ} {A P C : P41} {e g x y : ℤ}
    (nn : 5≤n) (t : GuardCut42 n H R A P C T e g)
    (room : 2*(reserve42 H R t.charges t.z g+y)+2≤(n:ℤ))
    (moreDepth : Edge n (reserve42 H R t.charges t.z g+y) t.b)
    (moreTravel : Approach42 n t.k (e-(t.j:ℤ)+x) t.w t.b) :
    2*e+g+(t.z:ℤ)-2*(t.charges:ℤ)-(H:ℤ)-(R:ℤ)-10+2*x+y≤2*(T:ℤ) := by
  have h := directionalInterior42 nn room moreTravel moreDepth t.start t.tail
  have tim := t.time
  dsimp [reserve42,floorSoft41] at h
  omega

theorem thinBill42 {n H T : ℕ} {A P C : P41} {e g : ℤ}
    (nn : 5≤n) (t : GuardCut42 n H 7 A P C T e g)
    (h : t.j≤t.z+H ∧ reserve42 H 7 t.charges t.z g≤1) :
    10*e+8*g-10*(H:ℤ)-114≤10*(T:ℤ) := by
  have lt := h.1
  have low := h.2
  have count := t.cost
  have tim := t.time
  have king := edgeDepth41.mp t.kingMargin
  have face := face41 nn t.start.2.2.1 t.start.2.1
    (apart41 t.start.2.2.2.2.2.1 t.start.2.2.2.2.2.2.1)
    t.start.2.2.2.2.2.2.2 t.tail
  dsimp [reserve42,floorSoft41] at low
  omega

#print axioms directionalInterior42
#print axioms exitBill42
#print axioms thinBill42
end OMA.S_oeis_a225551.SolLower42
