import L82Join
import L82Contact

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower75 SolLower76
open private prefixStart68 from L68Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g82s" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,cyW71,cyQ71,cyB71,soldW72,unsoldB72,
    OnBoard,KAdj,abs_le,close57,Apart,Prod.ext_iff,DefenseLine,sideDist42,uf71,
    dec68,frame072,width45,floors45,Stock68,plus75] at * <;> omega))

/-- Concatenate the recorded turns and replies, preserving both stocks'
Boolean transition as well as the Queen and paid counts. -/
theorem appendBank82 {n J Z P j z p : ℕ} {A Q0 B0 w q b U Q f : P45} {hot : Bool}
    (pre : BankLine68 n A Q0 B0 J Z P true w q b)
    (tail : BankLine68 n w q b j z p hot U Q f) :
    BankLine68 n A Q0 B0 (J+j) (Z+z) (P+p) hot U Q f := by
  induction tail with
  | nil => simpa using pre
  | king _ m r e ih => simpa only [Nat.add_assoc] using ih.king m r e
  | unarmed _ a m e r ne ih => simpa only [Nat.add_assoc] using ih.unarmed a m e r ne
  | armed _ m e r ne ih => simpa only [Nat.add_assoc] using ih.armed m e r ne
  | earned _ a m e r ne ih => simpa only [Nat.add_assoc] using ih.earned a m e r ne
  | paid _ a ac m e r ne ih => simpa only [Nat.add_assoc] using ih.paid a ac m e r ne

theorem addTwoBill82 {M F R : R45} {z p : ℕ}
    (b : Bill68 (dec68 (dec68 M none) none) F R z p) :
    Bill68 M F R (2+z) p ∧ total68 R+2≤((2+z:ℕ):ℤ)-(p:ℤ) := by
  obtain ⟨le,fees,total,eq⟩ := b
  refine ⟨⟨by omega,?_ ,by omega,?_⟩,by omega⟩
  · intro s
    have h := fees s
    exact ⟨h.1,by omega⟩
  · intro s
    have h := eq s
    simp [dec68] at h
    omega

structure ReservedCut82 (n T : ℕ) (A Q0 B0 : P45) (M : R45) where
  cut : BankCut68 n T A Q0 B0 M
  reserved : total68 cut.R+2≤(cut.z:ℤ)-(cut.p:ℤ)

/-- The early ordinary turns are not funding any later face quote.
Run the suffix on the actual reduced frame, then put the two real
turns back into the history, the budget, and the absolute clock. -/
theorem reserveCut82 {n T : ℕ} {A Q0 B0 : P45} {M : R45}
    (wide : width45 n M) (t : TwoOrdinary82 n T A Q0 B0 M M (fun _=>0) 0 0) :
    Nonempty (ReservedCut82 n T A Q0 B0 M) := by
  have narrower (s : Side42) : dec68 (dec68 M none) none s≤M s := by simp [dec68]; omega
  obtain ⟨c⟩ := traceBank68 (widthDown68 wide narrower)
    t.second.warm.2 t.second.warm.1 t.second.start t.second.win
  have hist := appendBank82 (ordinaryTrace82 t.allMoves) c.line
  have books := addTwoBill82 c.budget
  have runTime := t.clock
  have cutTime := c.time
  let a : BankCut68 n T A Q0 B0 M :=
    { j:=t.first.j+t.second.j+c.j, z:=2+c.z, p:=c.p, k:=c.k, hot:=c.hot,
      w:=c.w, q:=c.q, b:=c.b, F:=c.F, R:=c.R, line:=by simpa using hist,
      time:=by omega, budget:=books.1, travel:=traceTravel76 (bankRoot72 hist),
      cell:=c.cell, thin:=c.thin, st:=c.st, win:=c.win }
  exact ⟨⟨a,books.2⟩⟩

theorem reservedLower82 {n T : ℕ} {A Q0 B0 : P45} {M : R45} {e m : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤M s)
    (t : ReservedCut82 n T A Q0 B0 M) : 2*e+m-1≤2*(T:ℤ) := by
  let c := t.cut
  obtain ⟨a,thin⟩ := c.thin
  obtain ⟨s,eligible⟩ := hasEligible42 nn c.st c.win
  have share := t.reserved
  change total68 c.R+2≤(c.z:ℤ)-(c.p:ℤ) at share
  have nonneg (a : Side42) := (c.budget.2.1 a).1
  have room : c.R a≤total68 c.R := by
    have w := nonneg .west
    have e := nonneg .east
    have s := nonneg .south
    have n := nonneg .north
    cases a <;> simp only [total68] <;> omega
  have w := W s
  have go := c.travel s
  have arr := eligible.2
  have book := c.budget.2.2.2 a
  have dm := depth a
  have time := c.time
  omega

/-- This is the named contact and its actual root prefix, not a
global minimax lower bound. No amortization assumption is used. -/
theorem contactLower82 {l K : ℕ} (size : 9≤l)
    (win : Win (2*l+1) K (cyW71 l) (cyQ71 l) (cyB71 l)) :
    5*(l:ℤ)+2*(delay72 l:ℤ)-7≤2*((l+delay72 l+K:ℕ):ℤ) := by
  obtain ⟨t⟩ := contactTwo82 size win
  obtain ⟨c⟩ := reserveCut82 (by g82s) t
  have e (s : Side42) : (l:ℤ)-1≤sideDist42 (2*l+1) s (cyW71 l) := by cases s <;> g82s
  have d (s : Side42) : (l:ℤ)-4≤frame072 l s := le_rfl
  have k := reservedLower82 (by omega : 2≤2*l+1) e d c
  omega

theorem contactEvenMore82 {m K : ℕ} (size : 5≤m)
    (win : Win (2*(2*m)+1) K (cyW71 (2*m)) (cyQ71 (2*m)) (cyB71 (2*m))) :
    5*m-2≤2*m+1+K := by
  have h := contactLower82 (by omega : 9≤2*m) win
  have fact : (2*m)%2≠1 := by omega
  simp [delay72,fact] at h
  omega

/-- Starting from the old pre-sale position, the next move is
NOT restricted to its old Queen. King and Queen choices both
continue to a concrete old-clock settlement, with no first
forced extra face quote. A King move goes to a one-stock sheet,
not back to the old cold position. -/
theorem settlePreSale82 {l k : ℕ} (size : 9≤l)
    (win : Win (2*l+1) k (soldW72 l) (cyQ71 l) (unsoldB72 l)) :
    Nonempty (RootSettlement82 l (4+k)) := by
  cases k with
  | zero => exact win.elim
  | succ k =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have eq := K.1
      subst Q
      have mv := (Or.inl K : WMove (2*l+1) (soldW72 l) (cyQ71 l) (unsoldB72 l) U (cyQ71 l))
      obtain ⟨r,no,hold⟩ := preSaleKing82 (k:=k) size mv
      have hk : preSaleReturn82 l ≠ cyQ71 l := no
      obtain ⟨_,tail⟩ := all _ r
      have pre := preSaleBank72 size
      have hist := pre.king (next:=true) mv r hk
      have start := stepStart (prefixStart68 (rootStart72 size) (bankRoot72 pre)) mv r hk
      have bill : Bill68 (frame072 l) (frame072 l) (fun _=>0) 0 0 := by simp [Bill68,total68]
      obtain ⟨d⟩ := sponsorExit71 (by intro s; g82s) (by g82s) (by simpa only [plus75] using hold)
        bill start tail
      have path := appendBank82 hist (ordinaryTrace82 d.line)
      obtain ⟨cut⟩ := resumeBank82 path d.bill
        (by g82s) d.warm.2 (fun _ => d.warm.1) d.start d.win
      have cl := d.time
      have shift : (4+1+d.j)+(0+1)+d.k=4+(k+1) := by omega
      exact shift ▸ packSettlement82 size cut
    · have eq := qm.1
      subst U
      have h := settleEverySaleQueen82 size (Or.inr qm) all
      have cl : 5+k=4+(k+1) := by omega
      exact cl ▸ h

#print axioms appendBank82
#print axioms reserveCut82
#print axioms reservedLower82
#print axioms contactLower82
#print axioms contactEvenMore82
#print axioms settlePreSale82
end OMA.S_oeis_a225551.SolLower82
