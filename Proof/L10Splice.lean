module
public import L10PaidBreach
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9

/-- The exact charge for an axis change. The old reserve is not a
    permanent floor, and a new pair can be credited only on the same
    actual branch and with counters at the new white endpoint. -/
theorem paidRemount {s j z J Z : ℕ} {F G : Frame4 (2*s+9)} {H H' C m m' : ℤ}
    {w q b W Q B : Pt} (prev : Fence s F H C m j z w q b)
    (floor : 0≤m') (room : 2*m'+2≤(2*s+9:ℕ))
    (p : Pair (2*s+9) m' H' (G.toFun Q) (G.toFun B)) (gap : H'+2≤(G.toFun W).2)
    (pay : m-m'≤((Z:ℤ)-z)+(pathDebt (center s) W J-pathDebt (center s) w j)) :
    Fence s G H' C m' J Z W Q B := by
  have book := prev.budget
  exact ⟨floor,room,p,gap,by omega⟩

/-- Actual suffixes preserve both sources of spent credit. -/
theorem paidLineCredits {s l j z J Z : ℕ} {w q b W Q B : Pt}
    (p : PaidLine s j z w q b l J Z W Q B) :
    z≤Z ∧ pathDebt (center s) w j≤pathDebt (center s) W J := by
  induction p with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | step old move reply nt ih =>
    rcases move with ⟨rfl,_,ka,_,_⟩|⟨rfl,_⟩
    · have distinct := Ne.symm ka.1
      have travel := spreadStep (A:=center s) ka
      simp [jStep,zStep,distinct]
      unfold pathDebt at *
      omega
    · simp [jStep,zStep]
      omega

theorem settledLine {s l j z J Z : ℕ} {F : Frame4 (2*s+9)} {H C : ℤ}
    {w q b W Q B : Pt} (g : Fence s F H C 0 j z w q b)
    (suffix : PaidLine s j z w q b l J Z W Q B) (on : OnBoard (N s) B) :
    unpaid s J Z W B≤C := by
  exact settled g on (paidLineCredits suffix).1 (paidLineCredits suffix).2

/-- Reuse the terminal theorem with unchanged, actual counters. The
    zero-reserve test lets one leave the active fence entirely; a
    positive reserve alone does not justify such an exit. -/
theorem settledPaidEnd {s R r T l j z : ℕ} {B0 : P4}
    {c : FeeCut s R B0} {p : FeeReply c} (e : PaidEnd p)
    {F : Frame4 (2*s+9)} {H C : ℤ} {w q b : Pt}
    (gate : Fence s F H C 0 j z w q b)
    (suffix : PaidLine s j z w q b l e.j e.z e.w e.q e.b)
    (prefixCost : s+6≤r) (budget : r+R≤T) :
    3*((s:ℤ)+4)-1-C≤(T:ℤ) := by
  exact finishWithConstant e prefixCost budget (settledLine gate suffix e.start.2.2.1)

#print axioms paidRemount
#print axioms paidLineCredits
#print axioms settledLine
#print axioms settledPaidEnd
end OMA.S_oeis_a225551.SolLower10
