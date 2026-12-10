module
public import L12Low
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false

/-- A rear (lower y) pair whose depth and queen expenditure do not
    need any of the bank's existing king debt to meet the cap. -/
structure Rear (s : ℕ) (H C m : ℤ) (j z : ℕ) (w q b : P) : Prop where
  fence : Fence s (south s) H C m j z w q b
  clock : H+2≤(s:ℤ)+j+4
  noDebt : (s:ℤ)+2-m-z≤C

private theorem bankY {s l j z : ℕ} {w q b : P}
    (trail : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b) :
    w.2≤(s:ℤ)+j+4 := by
  have h := bankTravel trail
  simp [spread,max_le_iff,abs_le,tr] at h
  omega

/-- Mount away from the direction of a zero-debt king, without
    restarting the counters. In particular an old high seat [0,8]
    is eligible once White's row is at least [10]. -/
theorem rearAfterQueen {s l j : ℕ} {w q b Q : P}
    (pos : 1≤s) (depth : Edge (N s) (s:ℤ) b) (sep : b.2+2≤w.2)
    (trail : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j 2 w q b)
    (st : Start (N s) w q b) (m : WMove (N s) w q b w Q) :
    ∃ f, BMove (N s) w Q b f ∧
      (f=Q ∨ Rear s b.2 0 ((s:ℤ)-1) j 3 w Q f ∧
        PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) j 3 w Q f) := by
  have nq := (afterPlacement st m).2.2.2.1
  obtain ⟨f,r,h|pair⟩ := reset (m:=(s:ℤ)) (by omega) (by unfold N;omega)
    depth (le_refl _) sep nq
  · exact ⟨f,r,Or.inl h⟩
  · have clock := bankY trail
    have base : pathDebt (center s) (W0 s) 2=0 := by rw [shiftedDebt]; decide
    have book := (paidLineCredits trail).2
    have nef : f≠Q := by intro e;subst f; exact pair.choose_spec.2.2.1 (Or.inl rfl)
    have cont := PaidLine.step trail m r nef
    refine ⟨f,r,Or.inr ⟨⟨⟨by omega,by omega,pair,sep,by omega⟩,by omega,by omega⟩,?_⟩⟩
    simpa [jStep,zStep] using cont

/-- Multiple queen changes and arbitrary king waits are still paid
    within the SAME rear axis. Keep the actual bank line for its
    eventual reverse, and do not spend the king credit here. -/
theorem rearWithin {s l j z : ℕ} {H C m : ℤ} {w q b W Q : P}
    (g : Rear s H C m j z w q b) (pos : 0<m)
    (trail : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W Q) (stay : H+2≤W.2) :
    ∃ f, BMove (N s) W Q b f ∧ (f=Q ∨
      Rear s H C (if W=w then m-1 else m) (jStep j w W) (zStep z w W) W Q f ∧
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) (jStep j w W) (zStep z w W) W Q f) := by
  obtain ⟨f,r,cap|h⟩ := fenceStep g.fence pos st mv stay
  · exact ⟨f,r,Or.inl cap⟩
  · have ne : f≠Q := by
      intro e; subst f
      exact h.pair.choose_spec.2.2.1 (Or.inl rfl)
    have time := g.clock
    have spare := g.noDebt
    refine ⟨f,r,Or.inr ⟨⟨h,?_,?_⟩,PaidLine.step trail mv r ne⟩⟩
    · by_cases eq : W=w <;> simp [jStep,eq] <;> omega
    · by_cases eq : W=w <;> simp [zStep,eq] <;> omega

/-- Every actual first reversal through the retained y gate must
    pay at least one unit. This is relative to the bank origin,
    not a fresh two-square distance started at the latest queen. -/
theorem reverseCost {s l j z : ℕ} {H : ℤ} {w q b W : P}
    (time : H+2≤(s:ℤ)+j+4)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (mv : WMove (N s) w q b W q) (out : W.2<H+2) :
    1≤pathDebt (center s) W (j+1) := by
  have u := bankTravel hist
  have v := spreadStep (A:=W0 s) (sameQueenKing mv).1
  have env : spread (W0 s) W≤(j:ℤ)-1 := by omega
  simp [spread,max_le_iff,abs_le,tr] at env
  have limit : spread (center s) W≤(j:ℤ) := by
    simp [spread,max_le_iff,abs_le,tr]
    omega
  unfold pathDebt
  omega

/-- With one further column of actual horizontal slack the same
    reversal earns two, enough to both pay a pivot and reduce C by one. -/
theorem reverseCostTwo {s l j z : ℕ} {H : ℤ} {w q b W : P}
    (time : H+2≤(s:ℤ)+j+4) (side : |w.1-((s:ℤ)+4)|≤(j:ℤ)-2)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (mv : WMove (N s) w q b W q) (out : W.2<H+2) :
    2≤pathDebt (center s) W (j+1) := by
  have adj := (sameQueenKing mv).1
  have u := bankTravel hist
  have v := spreadStep (A:=W0 s) adj
  have env : spread (W0 s) W≤(j:ℤ)-1 := by omega
  simp [spread,max_le_iff,abs_le,tr] at env
  simp [KAdj,abs_le] at adj
  rw [abs_le] at side
  have limit : spread (center s) W≤(j:ℤ)-1 := by
    simp [spread,max_le_iff,abs_le,tr]
    omega
  unfold pathDebt
  omega

theorem rearReverse {s l j z : ℕ} {H m C : ℤ} {w q b W : P}
    (g : Rear s H C m j z w q b) (pos : 0<m)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W q) (out : W.2<H+2) :
    ∃ f, BMove (N s) W q b f ∧ (f=q ∨ ∃ a : Axis4,
      Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun b).2 C (m-1) (j+1) z W q f) := by
  have fresh := g.noDebt
  have cost := reverseCost g.clock hist mv out
  apply hingeFromFence g.fence pos st mv
  unfold Bill
  omega

theorem rearReverseRefund {s l j z : ℕ} {H m C : ℤ} {w q b W : P}
    (g : Rear s H C m j z w q b) (pos : 0<m) (side : |w.1-((s:ℤ)+4)|≤(j:ℤ)-2)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W q) (out : W.2<H+2) :
    ∃ f, BMove (N s) W q b f ∧ (f=q ∨ ∃ a : Axis4,
      Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun b).2 (C-1) (m-1) (j+1) z W q f) := by
  have fresh := g.noDebt
  have cost := reverseCostTwo g.clock side hist mv out
  apply hingeFromFence g.fence pos st mv
  unfold Bill
  omega

#print axioms rearAfterQueen
#print axioms rearWithin
#print axioms reverseCost
#print axioms reverseCostTwo
#print axioms rearReverse
#print axioms rearReverseRefund
end OMA.S_oeis_a225551.SolLower12
