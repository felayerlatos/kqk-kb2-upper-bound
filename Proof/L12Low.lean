module
public import L11Preempt
public import L11Protected
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def LowPair (p : P) (k : ℤ) : Prop :=
  (k=5 ∨ k=6) ∧ ¬DefenseLine p (0,k) ∧ ¬DefenseLine p (0,k+1)

private theorem toShort {p : P} {k : ℤ} (h : LowPair p k) : ShortRow k := by
  unfold LowPair at h
  rcases h.1 with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private theorem paidLo {s l J Z : ℕ} {W Q B : P}
    (p : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l J Z W Q B) :
    0≤pathDebt (center s) W J := by
  have E : pathDebt (center s) (W0 s) 2=0 := by rw [shiftedDebt]; decide
  have h := (paidLineCredits p).2
  omega

/-- Prefer a shorter pair whose two seats are both low. This is an
    actual black decision at the FIRST queen, before the later fork. -/
theorem chooseLow {s : ℕ} {p : P} {k : ℤ}
    (select : LowPair p k)
    (qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p)) :
    BMove (N s) (W0 s) (place s p) (B0 s) (place s (0,k+1)) ∧
    ShortCycle s 0 k (W0 s) (place s (0,k+1)) ∧
    PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 1 2 2 (W0 s) (place s p) (place s (0,k+1)) := by
  have black := (shortMount (s:=s) (toShort select) select.2.1 select.2.2).1
  have noncapture : place s (0,k+1)≠place s p := by
    intro e
    have h := placeEq.mp e
    rw [←h] at select
    exact select.2.2 (Or.inl rfl)
  have hist := PaidLine.step (PaidLine.nil (s:=s) (J:=2) (Z:=1)
    (A:=W0 s) (Q0:=Q0 s) (O:=B0 s)) qm black noncapture
  exact ⟨black,shortCycleEntry s k,by simpa [jStep,zStep] using hist⟩

/-- On the live branch, every King move either keeps the low cycle
    or turns it at the actual cumulative clock. No new origin is chosen. -/
theorem chooseLowKing {s t l : ℕ} {p w b U : P} {k : ℤ}
    (big : 1≤s) (sel : LowPair p k)
    (qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p))
    (cyc : ShortCycle s t k w b)
    (line : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l (t+2) 2 w (place s p) b)
    (mv : WMove (N s) w (place s p) b U (place s p)) :
    ∃ f, BMove (N s) U (place s p) b f ∧
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) (t+3) 2 U (place s p) f ∧
      (ShortCycle s (t+1) k U f ∨ Turned s (t+3) U (place s p) f) := by
  obtain ⟨f,r,h⟩ := shortCycleStep big (toShort sel) sel.2.1 sel.2.2 qm cyc mv
  have neq : f≠place s p := by
    intro e
    subst f
    rcases h with h|h
    · obtain ⟨_,_,_,_,seat⟩ := h
      by_cases parity : (t+1)%2=0
      · simp only [parity,if_true] at seat
        have hyp := placeEq.mp seat
        rw [hyp] at sel
        exact sel.2.2 (Or.inl rfl)
      · simp only [parity,if_false] at seat
        have hyp := placeEq.mp seat
        rw [hyp] at sel
        exact sel.2.1 (Or.inl rfl)
    · obtain ⟨F,H,m,_,_,gate⟩ := h
      exact gate.pair.choose_spec.2.2.1 (Or.inl rfl)
  have nr := Ne.symm (sameQueenKing mv).1.1
  have hline := PaidLine.step line mv r neq
  exact ⟨f,r,by simpa [jStep,zStep,nr] using hline,h⟩

/-- Every second queen from the chosen low cycle enters lower11
    immediately. The actual inherited J, and both queen charges, are
    retained together in the PaidLine attached to that same reply. -/
theorem chooseLowQueen {s t l : ℕ} {p w b Q : P} {k : ℤ}
    (big : 1≤s) (sel : LowPair p k) (cyc : ShortCycle s t k w b)
    (line : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l (t+2) 2 w (place s p) b)
    (st : Start (N s) w (place s p) b) (mv : WMove (N s) w (place s p) b w Q) :
    ∃ f, BMove (N s) w Q b f ∧ (f=Q ∨ ∃ a,
      Aligned s Q f a ∧ PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) (t+2) 3 w Q f) := by
  obtain ⟨within,_,_,_,eq⟩ := cyc
  let row := if t%2=0 then k+1 else k
  change b=place s (0,row) at eq
  have good : ShortRow row := by
    have rk := sel.1
    unfold row ShortRow
    split <;> omega
  subst b
  obtain ⟨f,r,cap|⟨a,g⟩⟩ := lowSeatReset big good within st mv
  · exact ⟨f,r,Or.inl cap⟩
  · have neq : f≠Q := by intro e; subst f; exact g.freeB (Or.inl rfl)
    have trail := PaidLine.step line mv r neq
    exact ⟨f,r,Or.inr ⟨a,g,by simpa [jStep,zStep] using trail⟩⟩

#print axioms chooseLow
#print axioms chooseLowKing
#print axioms chooseLowQueen
end OMA.S_oeis_a225551.SolLower12
