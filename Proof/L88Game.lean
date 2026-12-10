import L88Meter
import L87Connect

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower86 SolLower87

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2200000

/-- Horizon-aware closure. Acoustically changing an affordable
price is not enough: one Black reply simultaneously carries
the original clock, all surviving sides' two counters and Keep. -/
def Rule88 (n : ℕ) (M : R45) (I : ℕ → Seat87 → (Side42 → Meter88) → Prop) : Prop :=
  ∀ (x : Seat87) (g : Side42 → Meter88) (k : ℕ),
    I (k+1) x g → Bill68 M x.F x.R x.z x.p → Start n x.w x.q x.b →
    (∀ s,2≤x.F s) → Keep45 n (floors45 n x.F) x.q (k+1) x.w x.b →
    ∀ U Q,WMove n x.w x.q x.b U Q →
      BMove n U Q x.b Q ∨
      ∃ (f : P45) (d : Debit87) (g' : Side42 → Meter88),
        Turn87 n M x U Q f d ∧ I k (after87 x U Q f d) g' ∧
        Keep45 n (floors45 n (after87 x U Q f d).F) Q k U f ∧
        ∀ s,Eligible42 n k U f s →
          tick88 (g s) (mark87 n s x U d)=some (g' s)

/-- This uses the capped history carried on the actual path.
Past gaps are reconstructed for settlement, not sampled again. -/
theorem playCapped88 {n k : ℕ} {M : R45} {I : ℕ → Seat87 → (Side42 → Meter88) → Prop}
    {A x : Seat87} {r : Side42 → List Mark86} {g : Side42 → Meter88}
    (rule : Rule88 n M I) (mem : I k x g)
    (line : Trace87 n M A x r)
    (hist : ∀ s,Eligible42 n k x.w x.b s → History88 (r s) (g s))
    (bill : Bill68 M x.F x.R x.z x.p) (st : Start n x.w x.q x.b)
    (kept : Keep45 n (floors45 n x.F) x.q k x.w x.b) (win : Win n k x.w x.q x.b) :
    Nonempty (PairCut87 n (x.j+x.z+k) M A) := by
  induction k generalizing x r g with
  | zero => exact win.elim
  | succ k ih =>
    by_cases thin : ∃ s,x.F s≤1
    · exact ⟨⟨x,k+1,r,line,rfl,bill,thin,st,win,
        fun s h=>by obtain ⟨t,old,_⟩ := restoreHistory88 (hist s h);exact ⟨t,old⟩⟩⟩
    have deep (s : Side42) : 2≤x.F s := by by_contra! no;exact thin ⟨s,by omega⟩
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases rule x g k mem bill st deep kept U Q m with take|⟨f,d,g',move,next,held,checked⟩
    · exact ((all _ take).1 rfl).elim
    · let y := after87 x U Q f d
      have ur : y.w=U ∧ y.q=Q ∧ y.b=f := by cases d <;> exact ⟨rfl,rfl,rfl⟩
      have hist' (s : Side42) (h : Eligible42 n k y.w y.b s) :
          History88 (mark87 n s x U d::r s) (g' s) := by
        have live : Eligible42 n k U f s := by rw [←ur.1,←ur.2.2];exact h
        exact .step (hist s (eligibleBefore87 move h)) (checked s live)
      have tail : Win n k y.w y.q y.b := by rw [ur.1,ur.2.1,ur.2.2];exact (all _ move.black).2
      have keep' : Keep45 n (floors45 n y.F) y.q k y.w y.b := by
        rw [ur.1,ur.2.1,ur.2.2]
        exact held
      have out := ih next (.step line move) hist' move.book (stateAfter87 move st) keep' tail
      have eq : y.j+y.z+k=x.j+x.z+(k+1) := by
        have h := tick87 x U Q f d
        change y.j+y.z=x.j+x.z+1 at h
        omega
      exact eq ▸ out

#print axioms playCapped88
end OMA.S_oeis_a225551.SolLower88
