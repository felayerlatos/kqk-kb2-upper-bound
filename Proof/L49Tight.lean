import L49Cut

namespace OMA.S_oeis_a225551.SolLower49
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47 SolLower48
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- There is exactly one way for the signed quantity to increase:
both kings advance toward this face. All other rounds are free or
refund on this same path. -/
theorem leadRound49 {n s : ℕ} {a : Side42} {A C w q b U Q f : P45}
    (mv : WMove n w q b U Q) (rep : BMove n U Q b f) :
    lead49 n a A C U f (s+1)≤lead49 n a A C w b s+1 ∧
    (lead49 n a A C w b s<lead49 n a A C U f (s+1) ↔ jointStep47 n a w U b f=1) := by
  have W := whiteSide42 a mv
  have B := (abs_le.mp (kingSide42 (n:=n) a rep.2.1)).2
  simp [lead49,sumDepth49,jointStep47]
  omega

def LeadSafe49 (n s k : ℕ) (cap : R45) (A C w b : P45) : Prop :=
  ∀ a, Eligible42 n k w b a → lead49 n a A C w b s≤cap a

def TightReplies49 (n s k : ℕ) (cap : R45) (A C w b U f : P45) : Prop :=
  ∀ a, Eligible42 n k U f a → lead49 n a A C w b s=cap a →
    jointStep47 n a w U b f≠1

/-- Exact one-round condition. A removed candidate owes nothing.
All saturated candidates that survive must be checked for the same
reply, and no condition is imposed on a face with slack. -/
theorem tightIff49 {n s k : ℕ} {cap : R45} {A C w q b U Q f : P45}
    (mv : WMove n w q b U Q) (rep : BMove n U Q b f)
    (old : LeadSafe49 n s (k+1) cap A C w b) :
    LeadSafe49 n (s+1) k cap A C U f ↔ TightReplies49 n s k cap A C w b U f := by
  constructor
  · intro safe a can eq charge
    have inc := (leadRound49 (a:=a) (A:=A) (C:=C) (s:=s) mv rep).2.2 charge
    have h := safe a can
    omega
  · intro tight a can
    have h := old a (eligibleBack42 mv rep can)
    obtain ⟨inc,due⟩ := leadRound49 (a:=a) (A:=A) (C:=C) (s:=s) mv rep
    by_contra! no
    have capHit : lead49 n a A C w b s=cap a := by omega
    exact tight a can capHit (due.1 (by omega))

def TightPolicy49 (n K : ℕ) (cap : R45) (A C : P45) : ReplyPolicy49 :=
  fun j z w _ b U _ f =>
    ∀ k, j+z+(k+1)=K → LeadSafe49 n (j+z) (k+1) cap A C w b →
      TightReplies49 n (j+z) k cap A C w b U f

theorem tightTape49 {n K j z d k : ℕ} {cap : R45} {A H C w q b : P45} {last : Bool}
    (p : RealTape49 n (TightPolicy49 n K cap A C) A H C j z d last w q b)
    (time : j+z+k=K) (init : ∀ a, 0≤cap a) :
    LeadSafe49 n (j+z) k cap A C w b := by
  induction p generalizing k with
  | nil => intro a _; simpa [lead49] using init a
  | @king j z d last w q b U f p geo policy mv rep noc ih =>
    have clock : j+z+(k+1)=K := by omega
    have pred := ih clock
    have ans := (tightIff49 mv rep pred).2 (policy k clock pred)
    have eq : (j+1)+z=j+z+1 := by omega
    simpa only [eq] using ans
  | @queen j z d last w q b V f p geo policy mv ch rep noc ih =>
    have clock : j+z+(k+1)=K := by omega
    have pred := ih clock
    have ans := (tightIff49 mv rep pred).2 (policy k clock pred)
    have eq : j+(z+1)=j+z+1 := by omega
    simpa only [eq] using ans

theorem namedTightCriterion49 {n K : ℕ} {L goal : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (goalCap : goal≤3*L-1)
    (ready : Ready49 n K (TightPolicy49 n K (fun a=>3*L+eastWestOffset49 a-goal)
      (lowWhite43 L) (westSeat43 L)))
    (win : Win n K (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    goal≤L+4+(K:ℤ) := by
  refine namedLeadCriterion49 board big goalCap ready ?_ win
  intro c a can
  have initial (s : Side42) : 0≤3*L+eastWestOffset49 s-goal := by
    cases s <;> simp [eastWestOffset49] <;> omega
  have z := (tightTape49 c.path c.time initial) a can
  dsimp only at z
  omega

#print axioms leadRound49
#print axioms tightIff49
#print axioms tightTape49
#print axioms namedTightCriterion49
end OMA.S_oeis_a225551.SolLower49
