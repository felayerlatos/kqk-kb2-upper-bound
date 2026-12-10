module
public import L1Line
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower1
open KnightRun Shared
set_option linter.unnecessarySeqFocus false

/-- A stopping point of the high-strip strategy against the proposed
    winning plan. The cap marks exhaustion of the reserved side room. -/
structure Cut (n d R T : ℕ) (A Q0 O : Sq) where
  j : ℕ
  z : ℕ
  k : ℕ
  w : Sq
  q : Sq
  b : Sq
  time : j+z+k=T
  cap : j+z≤R
  marked : Marked n d A Q0 O j z w q b
  tail : Win n k w q b
  stop : j+z=R ∨ A.2-O.2+downDebt A w j z-3≤2*((j:ℤ)+z)

private theorem buildStop {n d R : ℕ} {A Q0 O : Sq} (room : HighRoom n d R O)
    (k : ℕ) {j z : ℕ} {w q b : Sq} (cap : j+z≤R)
    (p : Marked n d A Q0 O j z w q b) (win : Win n k w q b) :
    Nonempty (Cut n d R (j+z+k) A Q0 O) := by
  induction k generalizing j z w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases done_ : j+z=R
    · exact ⟨⟨j,z,k+1,w,q,b,rfl,cap,p,win,Or.inl done_⟩⟩
    obtain ⟨W,Q,wm,live,all⟩ := win
    by_cases keep : b.2+3≤W.2
    · obtain ⟨f,bm,take|⟨J,Z,total,s⟩⟩ := turnCovered room p (by omega) wm keep
      · exact False.elim ((all f bm).1 take)
      · have result := ih (j:=J) (z:=Z) (by omega) s (all f bm).2
        rwa [show J+Z+k=j+z+(k+1) by omega] at result
    · have yd := (afterPlacement p.2.1 wm).2.2.2.2.2.2
      have yy := abs_le.mp (lineLimits p.1).2.2.1
      refine ⟨⟨j,z,k+1,w,q,b,rfl,cap,p,⟨W,Q,wm,live,all⟩,Or.inr ?_⟩⟩
      unfold downDebt
      omega

theorem findCut {n d R T : ℕ} {A Q0 O : Sq}
    (room : HighRoom n d R O) (p : Start n A Q0 O) (win : Win n T A Q0 O) :
    Nonempty (Cut n d R T A Q0 O) := by
  simpa only [zero_add] using buildStop room T (by omega)
    (show Marked n d A Q0 O 0 0 A Q0 O from ⟨.nil,p,Or.inl rfl⟩) win

private theorem depthUnpaid {n k : ℕ} {w q b : Sq} (p : Start n w q b)
    (d : Edge n (k:ℤ) b) : ¬Win n k w q b := by
  have ⟨_,qon,_,_,qb,wb,apart,_⟩ := p
  apply SolRim20.depthBlocked qon qb
  · unfold SolRim20.covers
    simp [KAdj,abs_le,Prod.ext_iff] at wb apart
    omega
  · simpa [Edge,SolRim20.depth] using d

private theorem edgeWalk {n : ℕ} {e : ℤ} {A w : Sq} (p : Edge n e A) :
    Edge n (e-spread A w) w := by
  have hx := abs_le.mp (le_max_left |w.1-A.1| |w.2-A.2|)
  have hy := abs_le.mp (le_max_right |w.1-A.1| |w.2-A.2|)
  change -spread A w≤w.1-A.1 ∧ w.1-A.1≤spread A w at hx
  change -spread A w≤w.2-A.2 ∧ w.2-A.2≤spread A w at hy
  unfold Edge at p ⊢
  omega

private theorem tailMinimum {n d R T : ℕ} {A Q0 O : Sq}
    (room : HighRoom n d R O) (c : Cut n d R T A Q0 O) :
    d+1≤c.k := by
  have ed := (markedFacts room c.marked).1
  by_contra nought
  have v : Edge n (c.k:ℤ) c.b := by unfold Edge at ed ⊢;omega
  exact depthUnpaid c.marked.2.1 v c.tail

/-- Unconditional joint inequality for the high phase, on all board
    sizes with the stated physical reserve. -/
theorem guardedBill {n d R T : ℕ} {A Q0 O : Sq}
    (room : HighRoom n d R O) (p : Start n A Q0 O) (win : Win n T A Q0 O) :
    ∃ c : Cut n d R T A Q0 O,
      Edge n d c.b ∧ c.b.1≤O.1+(c.z:ℤ)+1 ∧
      0≤pathDebt A c.w c.j ∧
      2*(d:ℤ)+2+min (2*(R:ℤ)) (A.2-O.2+(c.z:ℤ)+pathDebt A c.w c.j-3)≤2*(T:ℤ) := by
  obtain ⟨c⟩ := findCut room p win
  obtain ⟨ed,fx⟩ := markedFacts room c.marked
  have l := (lineLimits c.marked.1).1
  have ctime := c.time
  have past := tailMinimum room c
  have signY : A.2-c.w.2≤spread A c.w := by
    have y := abs_le.mp (le_max_right |c.w.1-A.1| |c.w.2-A.2|)
    unfold spread
    omega
  refine ⟨c,ed,fx,?_,?_⟩
  · unfold pathDebt
    omega
  · have gate := c.stop
    unfold downDebt at gate
    unfold pathDebt
    rcases gate with full|hi <;> omega

/-- Exact signature (with the same definitions) of the old odd-cap
    CappedClock.oddInterior. Explicit seam for the separate Lean cache. -/
def OddCapAt (h : ℕ) : Prop :=
  ∀ {k : ℕ} {w q b : Sq} {e g : ℤ},
    2≤h → Edge (2*h+1) e w → Edge (2*h+1) g b →
    OnBoard (2*h+1) b → OnBoard (2*h+1) q → q≠b → Apart w b →
    ¬Attacked w q b → Win (2*h+1) k w q b →
    2*e+min g ((h:ℤ)-1)-5≤2*(k:ℤ)

/-- The old odd-cap endgame inequality is evaluated at the same cut,
    with the same white debt and black depth. The explicit argument
    isolates the old verifier from this module's memory budget. -/
theorem jointBill {h d R T : ℕ} {e : ℤ} {A Q0 O : Sq}
    (suffix : OddCapAt h) (big : 2≤h) (dlim : d+1≤h) (edgeA : Edge (2*h+1) e A)
    (room : HighRoom (2*h+1) d R O) (p : Start (2*h+1) A Q0 O)
    (win : Win (2*h+1) T A Q0 O) :
    ∃ c : Cut (2*h+1) d R T A Q0 O,
      Edge (2*h+1) d c.b ∧ c.b.1≤O.1+(c.z:ℤ)+1 ∧
      0≤pathDebt A c.w c.j ∧
      2*e+(d:ℤ)-5+2*((c.z:ℤ)+pathDebt A c.w c.j)≤2*(T:ℤ) ∧
      2*(d:ℤ)+2+min (2*(R:ℤ)) (A.2-O.2+(c.z:ℤ)+pathDebt A c.w c.j-3)≤2*(T:ℤ) := by
  obtain ⟨c,ed,fx,debt,bill⟩ := guardedBill room p win
  obtain ⟨_,qo,bo,_,qb,wb,ka,safe⟩ := c.marked.2.1
  have apart : Apart c.w c.b := by
    simp [Apart,KAdj,abs_le,Prod.ext_iff] at wb ka ⊢
    omega
  have odd := suffix (e:=e-spread A c.w) (g:=(d:ℤ)) big (edgeWalk edgeA) ed
    bo qo qb apart safe c.tail
  rw [min_eq_left (by omega : (d:ℤ)≤(h:ℤ)-1)] at odd
  have ctime := c.time
  refine ⟨c,ed,fx,debt,?_,bill⟩
  unfold pathDebt
  omega

#print axioms findCut
#print axioms guardedBill
#print axioms jointBill
end OMA.S_oeis_a225551.SolLower1
