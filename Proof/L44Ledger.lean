import L43Pivot

namespace OMA.S_oeis_a225551.SolLower44
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Absolute earliest clock allowed by the two physical necessary
conditions, NOT distance-to-mate. -/
def edgeNeed44 (n : ℕ) (w b : P41) (a : Side42) : ℤ :=
  max (sideDist42 n a b+1) (sideDist42 n a w-1)

theorem needIff44 {n k : ℕ} {w b : P41} {a : Side42} :
    Eligible42 n k w b a ↔ edgeNeed44 n w b a≤(k:ℤ) := by
  simp [Eligible42,edgeNeed44,max_le_iff] <;> omega

/-- The prefix-adjusted WHITE part of the clock, separately for each
true edge. q/hypothetical shifts of a Black seat don't occur in it. -/
def paid44 (n : ℕ) (t : ℤ) (w : P41) (s : Side42) : ℤ :=
  t+sideDist42 n s w

theorem keepWhiteBill44 {n : ℕ} {t : ℤ} {w q b U Q : P41}
    (s : Side42) (m : WMove n w q b U Q) :
    paid44 n t w s≤paid44 n (t+1) U s := by
  have step := whiteSide42 s m
  unfold paid44
  omega

/-- Queen relocation adds one on every White approach ledger, and
cannot revive any ray-independent physically excluded mate edge. -/
theorem queenSwitch44 {n k : ℕ} {t : ℤ} {w q b Q B : P41}
    (m : WMove n w q b w Q) (rep : BMove n w Q b B) :
    ∀ s, paid44 n (t+1) w s=paid44 n t w s+1 ∧
      (Eligible42 n k w B s → Eligible42 n (k+1) w b s) := by
  intro s
  exact ⟨by simp [paid44] <;> omega,eligibleBack42 m rep⟩

def debt44 (n : ℕ) (j : ℕ) (a w : P41) (s : Side42) : ℤ :=
  (j:ℤ)+sideDist42 n s w-sideDist42 n s a

theorem safeDebt44 {n j z c : ℕ} {l : Bool} {A P C w q b : P41}
    (p : Tape41 n A P C j z c l w q b) (s : Side42) :
    0≤debt44 n j A w s := by
  obtain ⟨F,S,R,_,_,h⟩ := sideCounts42 p s
  unfold debt44
  omega

/-- Exact no-reset decomposition on a prefix. The debt of E cannot
be used on S, but the truly paid Queen steps appear in all entries. -/
theorem splitPaid44 (n j z : ℕ) (base : ℤ) (a w : P41) (s : Side42) :
    paid44 n (base+(j:ℤ)+(z:ℤ)) w s =
    base+sideDist42 n s a+(z:ℤ)+debt44 n j a w s := by
  unfold paid44 debt44
  omega

/-- Named earliest Q(L+2,L+2): the child thresholds are expressed
on the PARENT clock, with the actual spent Queen turn added. -/
theorem pivotEdgeTable44 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) :
    (∀ s, edgeNeed44 n (lowWhite43 L) (lip43 L) s =
      match s with | .west => L+5 | .east => L | .south => L+2 | .north => L) ∧
    (∀ s, 1+edgeNeed44 n (lowWhite43 L) (westSeat43 L) s =
      match s with | .west => L+5 | .east => L+1 | .south => L+2 | .north => L+2) := by
  constructor <;> intro s <;> cases s <;> simp [edgeNeed44,sideDist42,board] <;> omega

theorem pivotDebt44 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) :
    ∀ s, debt44 n 1 (cw42 L) (lowWhite43 L) s =
      match s with | .west => 0 | .east => 2 | .south => 0 | .north => 2 := by
  intro s
  cases s <;> simp [debt44,sideDist42] <;> omega

/-- At this early entry and a normal long trial clock, changing the
reply cannot cure the constant credit of the uniform southwest
certificate. At least East and North remain physical candidates
for ALL legal Black replies (and all four when k>=L+6). -/
theorem unavoidableFarCandidates44 {n k : ℕ} {L : ℤ} {B : P41}
    (board : (n:ℤ)=2*L+1) (clock : L+1≤(k:ℤ))
    (rep : BMove n (lowWhite43 L) (checkQ43 L) (lip43 L) B) :
    Eligible42 n k (lowWhite43 L) B .east ∧
    Eligible42 n k (lowWhite43 L) B .north ∧
    ((L+6≤(k:ℤ)) → ∀ s, Eligible42 n k (lowWhite43 L) B s) := by
  have near := rep.2.1
  simp [KAdj,abs_le] at near
  constructor
  · simp [Eligible42,sideDist42] <;> omega
  constructor
  · simp [Eligible42,sideDist42] <;> omega
  · intro h s
    cases s <;> simp [Eligible42,sideDist42] <;> omega

theorem pivotScalarCap44 {n k : ℕ} {L x : ℤ} {B : P41}
    (board : (n:ℤ)=2*L+1) (clock : L+1≤(k:ℤ))
    (rep : BMove n (lowWhite43 L) (checkQ43 L) (lip43 L) B)
    (spare : ∀ s, Eligible42 n k (lowWhite43 L) B s →
      (s=.east ∨ s=.north) → L-1+x≤sideDist42 n s (lowWhite43 L)) :
    x≤2 := by
  have v := spare .east (unavoidableFarCandidates44 board clock rep).1 (Or.inl rfl)
  simp [sideDist42] at v
  omega

#check pivotEdgeTable44
#print axioms queenSwitch44
#print axioms safeDebt44
#print axioms splitPaid44
#print axioms pivotEdgeTable44
#print axioms pivotDebt44
#print axioms pivotScalarCap44
end OMA.S_oeis_a225551.SolLower44
