import L45Run

namespace OMA.S_oeis_a225551.SolLower45
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44

def kingCredit45 (n : ℕ) (A w : P45) (j : ℕ) (s : Side42) : ℤ :=
  (j:ℤ)+sideDist42 n s w-sideDist42 n s A

/-- No move credit can be transferred between faces. Each face's actual
post-cut receipt equals the start receipt plus true directional King
credit minus its own individually counted Queen-block repairs. -/
theorem fullReceipt45 {n T : ℕ} {A Q B : P45} {M : R45}
    (t : RectCut45 n T A Q B M) (s : Side42) (a : ℤ) :
    0≤kingCredit45 n A t.w t.j s ∧
    receipt45 n (a+(t.j:ℤ)+(t.z:ℤ)) t.F t.w s =
      receipt45 n a M A s+kingCredit45 n A t.w t.j s-t.repairs s := by
  have tr := t.travel s
  have cost := t.budget s
  unfold receipt45 paid44 kingCredit45
  omega

/-- Keep the exact white credit for ANY physically eligible final face.
The thinned Black face may differ; its loss is still at most the true
number of separated Queen blocks on this one line. -/
theorem everyEligibleBill45 {n T : ℕ} {A Q B : P45} {M : R45}
    (t : RectCut45 n T A Q B M) {s a : Side42} (thin : t.F s≤1)
    (can : Eligible42 n t.remains t.w t.b a) :
    sideDist42 n a A+M s-2+kingCredit45 n A t.w t.j a≤(T:ℤ)+t.repairs s := by
  have clock := t.time
  have cost := t.budget s
  have king := can.2
  unfold kingCredit45
  omega

/-- If the clock of the real early branch is short of 3L-4 by δ, an
eventual candidate side has to be within L-δ of the White king at the
cut, and has to explain the shortfall by actual Queen-block heads.
East and North require an additional two heads at the early entrance. -/
theorem shortValue45 {n T : ℕ} {L δ : ℤ}
    (_board : (n:ℤ)=2*L+1) (short : L+4+(T:ℤ)≤3*L-4-δ)
    (t : RectCut45 n T (lowWhite43 L) (checkQ43 L) (westSeat43 L) (fun _=>L-5))
    (a : Side42) (can : Eligible42 n t.remains t.w t.b a) :
    kingCredit45 n (lowWhite43 L) t.w t.j a+δ+
        (sideDist42 n a (lowWhite43 L)-(L-1))≤(t.heads:ℤ) ∧
      sideDist42 n a t.w≤L-δ := by
  obtain ⟨s,thin⟩ := t.thin
  have law := everyEligibleBill45 t thin can
  have maxDebit := (t.debit s).2
  have rank : (t.heads:ℤ)≤(t.j:ℤ)+1 := by
    have h := t.separated
    have b : bit41 t.last≤1 := by cases t.last <;> decide
    omega
  constructor
  · omega
  · unfold kingCredit45 at law
    omega

/-- The last record is a single cut with a genuine continuation.
If δ>0, opposite true edges cannot BOTH remain eligible there. -/
theorem shortOpposites45 {n T : ℕ} {L δ : ℤ}
    (board : (n:ℤ)=2*L+1) (pos : 0<δ) (short : L+4+(T:ℤ)≤3*L-4-δ)
    (t : RectCut45 n T (lowWhite43 L) (checkQ43 L) (westSeat43 L) (fun _=>L-5)) :
    ¬(Eligible42 n t.remains t.w t.b .west ∧ Eligible42 n t.remains t.w t.b .east) ∧
    ¬(Eligible42 n t.remains t.w t.b .south ∧ Eligible42 n t.remains t.w t.b .north) := by
  constructor
  · intro h
    have l := (shortValue45 board short t .west h.1).2
    have r := (shortValue45 board short t .east h.2).2
    simp [sideDist42] at l r
    omega
  · intro h
    have l := (shortValue45 board short t .south h.1).2
    have r := (shortValue45 board short t .north h.2).2
    simp [sideDist42] at l r
    omega

#print axioms fullReceipt45
#print axioms everyEligibleBill45
#print axioms shortValue45
#print axioms shortOpposites45
end OMA.S_oeis_a225551.SolLower45
