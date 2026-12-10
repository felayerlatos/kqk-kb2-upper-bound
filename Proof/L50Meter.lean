import L49Tight

namespace OMA.S_oeis_a225551.SolLower50
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def cap50 (g : ℤ) (a : Side42) : ℤ := g+eastWestOffset49 a

theorem namedUniform50 {n s : ℕ} {L g : ℤ} {w b : P45}
    (board : (n:ℤ)=2*L+1) (a : Side42) :
    lead49 n a (lowWhite43 L) (westSeat43 L) w b s≤cap50 g a ↔
      2*L-2-g-(s:ℤ)≤sumDepth49 n a w b := by
  unfold lead49 cap50
  rw [namedSum49 board]
  omega

theorem namedTight50 {n s : ℕ} {L g : ℤ} {w b : P45}
    (board : (n:ℤ)=2*L+1) (a : Side42) :
    lead49 n a (lowWhite43 L) (westSeat43 L) w b s=cap50 g a ↔
      sumDepth49 n a w b=2*L-2-g-(s:ℤ) := by
  unfold lead49 cap50
  rw [namedSum49 board]
  omega

/-- An actual +1 step in a live face cannot retire that face on
the same reply: both of its distance tests advance by one. -/
theorem advanceStays50 {n k : ℕ} {a : Side42} {w U b f : P45}
    (old : Eligible42 n (k+1) w b a) (fee : jointStep47 n a w U b f=1) :
    Eligible42 n k U f a := by
  unfold jointStep47 at fee
  split at fee
  · rename_i both
    rcases both with ⟨advance,hop⟩
    rcases old with ⟨bd,wd⟩
    unfold Eligible42
    constructor <;> omega
  · omega

/-- Equivalent test using the live faces BEFORE observing the reply.
Thus a would-be jointly charged live face is not excused by a
hypothetical retirement on an alternative reply. -/
theorem tightBefore50 {n s k : ℕ} {cap : R45} {A C w q b U Q f : P45}
    (m : WMove n w q b U Q) (rep : BMove n U Q b f)
    (old : LeadSafe49 n s (k+1) cap A C w b) :
    LeadSafe49 n (s+1) k cap A C U f ↔
      ∀ a, Eligible42 n (k+1) w b a → lead49 n a A C w b s=cap a →
        jointStep47 n a w U b f≠1 := by
  rw [tightIff49 m rep old]
  constructor
  · intro next a can tight fee
    exact next a (advanceStays50 can fee) tight fee
  · intro prev a can tight
    exact prev a (eligibleBack42 m rep can) tight

#print axioms namedUniform50
#print axioms namedTight50
#print axioms advanceStays50
#print axioms tightBefore50
end OMA.S_oeis_a225551.SolLower50
