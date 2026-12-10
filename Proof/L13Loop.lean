module
public import L13Wait
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower13
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12

def RearCredit (s j z : ℕ) (w q b : P) : Prop :=
  ∃ H C m : ℤ, C≤0 ∧ Rear s H C m j z w q b

def AxisCredit (s j z : ℕ) (w q b : P) : Prop :=
  ∃ F : Frame4 (N s), ∃ H C m : ℤ, C≤0 ∧ Fence s F H C m j z w q b

def SettledAt (s j z : ℕ) (w q b : P) : Prop :=
  ∀ (l J Z : ℕ) (U Q B : P),
    PaidLine s j z w q b l J Z U Q B → OnBoard (N s) B → unpaid s J Z U B≤0

theorem readyAtThree {s j : ℕ} {w q b : P} (h : SeatReady s j w q b) :
    RearCredit s j 3 w q b := h

/-- Start the selected east phase on the actual first queen, then
    the actual second queen, with the original bank origin. For the
    complement of the ten retain the stronger existing baffle rule. -/
theorem eastJoined {s : ℕ} {p : P} (big : 1≤s)
    (second : WMove (N s) (W0 s) (PQueen s) (DN s) (W0 s) (place s p)) :
    BMove (N s) (W0 s) (PQueen s) (B0 s) (DN s) ∧
    ∃ f, BMove (N s) (W0 s) (place s p) (DN s) f ∧
      (f=place s p ∨
        PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 2 2 3 (W0 s) (place s p) f ∧
         (f=DB s ∨ Walkway s 4 2 (W0 s) (place s p) f)) :=
  ⟨(selectElbow elbowOneFive (s:=s) highOnlyMove).1,eastEveryEarliestQueen big second⟩

/-- The common interface is not a one-round upper certificate.
    Staying behind preserves RearCredit and the SAME bank history
    for the next actual move, of either piece. A first reversal
    returns a paid axis change with the same (possibly negative)
    allowance. At zero reserve no axis assumption is needed again. -/
theorem rearAgain {s l j z : ℕ} {w q b U Q : P}
    (g : RearCredit s j z w q b)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b U Q) :
    SettledAt s j z w q b ∨
    ∃ f, BMove (N s) U Q b f ∧ (f=Q ∨
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) (jStep j w U) (zStep z w U) U Q f ∧
       (RearCredit s (jStep j w U) (zStep z w U) U Q f ∨
        AxisCredit s (jStep j w U) (zStep z w U) U Q f)) := by
  obtain ⟨H,C,m,cap,g⟩:=g
  by_cases zero : m=0
  · left
    subst m
    intro l J Z U Q B suffix on
    exact le_trans (settledLine g.fence suffix on) cap
  · right
    have mPos : 0<m := lt_of_le_of_ne g.fence.floor (Ne.symm zero)
    by_cases stay : H+2≤U.2
    · obtain ⟨f,r,capQ|⟨a,t⟩⟩ := rearWithin g mPos hist st mv stay
      · exact ⟨f,r,Or.inl capQ⟩
      · exact ⟨f,r,Or.inr ⟨t,Or.inl ⟨H,C,_,cap,a⟩⟩⟩
    · have actual := mv
      rcases actual with ⟨eq,_,adj,_,_⟩|⟨eq,_⟩
      · subst Q
        obtain ⟨f,r,capQ|⟨ax,a⟩⟩ := rearReverse g mPos hist st mv (lt_of_not_ge stay)
        · exact ⟨f,r,Or.inl capQ⟩
        · have neq : f≠q := by intro e;subst f;exact a.pair.choose_spec.2.2.1 (Or.inl rfl)
          have diff := Ne.symm adj.1
          refine ⟨f,r,Or.inr ⟨PaidLine.step hist mv r neq,Or.inr ⟨coreFrame (N s) ax,((coreFrame (N s) ax).toFun b).2,C,m-1,cap,?_⟩⟩⟩
          simpa [jStep,zStep,diff] using a
      · subst U
        exact (stay g.fence.sep).elim

/-- The two very small odd boards have already spent enough at the
    three-queen cut. This is an endpoint statement, not a fabricated
    legal reply to a queen that may actually stalemate there. -/
theorem smallAfterThree {s l j z : ℕ} {w q b : P} (small : s≤1) (spent : 3≤z)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b) (on : OnBoard (N s) b) :
    unpaid s j z w b≤0 := by
  have init : pathDebt (center s) (W0 s) 2=0 := by rw [shiftedDebt];decide
  have p := (paidLineCredits hist).2
  have d :
    Edge (N s) 0 b := by simpa [Edge,OnBoard] using on
  have g : 0≤trueDepth (2*s+9) b := edgeIffDepth.mp d
  unfold unpaid
  omega

#print axioms eastJoined
#print axioms rearAgain
#print axioms smallAfterThree
end OMA.S_oeis_a225551.SolLower13
