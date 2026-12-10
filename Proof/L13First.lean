module
public import L13Loop
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower13
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12
set_option linter.unusedSimpArgs false

/-- The other early timing: after K[4,7] ...[2,7] the selected
    black seat has actual depth s+1. Use that depth, rather than
    the weaker s kept by the previous elbow certificate. -/
theorem eastQueenOnSeven {s l : ℕ} {Q : P}
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l 3 2 (DW s) (PQueen s) (DM s))
    (st : Start (N s) (DW s) (PQueen s) (DM s))
    (m : WMove (N s) (DW s) (PQueen s) (DM s) (DW s) Q) :
    ∃ f, BMove (N s) (DW s) Q (DM s) f ∧ (f=Q ∨
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) 3 3 (DW s) Q f ∧
      ∃ a : Axis4, Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun (DM s)).2
       (-1) (s:ℤ) 3 3 (DW s) Q f) := by
  have deep : Edge (N s) ((s:ℤ)+1) (DM s) := by
    simp [Edge,tr,N]
    omega
  have bill : Bill s 3 3 (DW s) (-1) ((s:ℤ)+1-1) := by
    unfold Bill
    rw [shiftedDebt,show pathDebt (4,4) (4,7) 3=0 by decide]
    omega
  obtain ⟨f,r,cap|⟨a,g⟩⟩ := hinge st m deep (by omega) (by unfold N;omega) bill
  · exact ⟨f,r,Or.inl cap⟩
  · have ne : f≠Q := by intro e;subst f;exact g.pair.choose_spec.2.2.1 (Or.inl rfl)
    have line := PaidLine.step hist m r ne
    have same : (s:ℤ)+1-1=(s:ℤ) := by omega
    rw [same] at g
    exact ⟨f,r,Or.inr ⟨by simpa [jStep,zStep] using line,a,g⟩⟩

/-- One real spare layer tolerates one further king change of axis
    without claiming that the king paid for it. The resulting cap
    is zero, so this cannot be used to spend the same layer twice.
    Queen changes use hingeQueen and keep the negative allowance. -/
theorem useOneSpare {s j z : ℕ} {F : Frame4 (N s)} {H m : ℤ} {w q b U : P}
    (g : Fence s F H (-1) m j z w q b) (pos : 0<m)
    (st : Start (N s) w q b) (step : WMove (N s) w q b U q) :
    ∃ f, BMove (N s) U q b f ∧ (f=q ∨ ∃ a : Axis4,
      Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun b).2 0 (m-1) (j+1) z U q f) := by
  apply hingeKing g pos st step
  have bound := spreadStep (A:=center s) (sameQueenKing step).1
  unfold pathDebt
  omega

#print axioms eastQueenOnSeven
#print axioms useOneSpare
end OMA.S_oeis_a225551.SolLower13
