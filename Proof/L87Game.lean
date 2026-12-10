import L87Trace
import L86Bridge

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower71 SolLower86

open private changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2250000

/-- Quantifier order is intentional. The SAME reply and price
must remain good for every still eligible side, and each successor
has to be in the invariant before the next White move is known. -/
def Rule87 (n : ℕ) (M : R45) (I : Seat87 → (Side42 → Meter87) → Prop) : Prop :=
  ∀ (x : Seat87) (g : Side42 → Meter87) (k : ℕ),
    I x g → Bill68 M x.F x.R x.z x.p → Start n x.w x.q x.b →
    (∀ s, 2≤x.F s) → Keep45 n (floors45 n x.F) x.q (k+1) x.w x.b →
    ∀ U Q, WMove n x.w x.q x.b U Q →
      BMove n U Q x.b Q ∨
      ∃ (f : P45) (a : Debit87) (g' : Side42 → Meter87),
        Turn87 n M x U Q f a ∧
        I (after87 x U Q f a) g' ∧
        Keep45 n (floors45 n (after87 x U Q f a).F) Q k U f ∧
        ∀ s, Eligible42 n k U f s → Advance87 (g s) (mark87 n s x U a) (g' s)

structure PairCut87 (n T : ℕ) (M : R45) (A : Seat87) where
  last : Seat87
  tail : ℕ
  words : Side42 → List Mark86
  line : Trace87 n M A last words
  time : last.j+last.z+tail=T
  bill : Bill68 M last.F last.R last.z last.p
  thin : ∃ s, last.F s≤1
  start : Start n last.w last.q last.b
  win : Win n tail last.w last.q last.b
  safe : ∀ s, Eligible42 n tail last.w last.b s → ∃ m, GatePath87 (words s) m

/-- Iterate on the original tail's White clock. Checking a new edge
never discards history: eligibleBefore87 transfers eligibility back
along the very same reply. -/
theorem playRule87 {n k : ℕ} {M : R45} {I : Seat87 → (Side42 → Meter87) → Prop}
    {A x : Seat87} {r : Side42 → List Mark86} {g : Side42 → Meter87}
    (rule : Rule87 n M I) (mem : I x g)
    (line : Trace87 n M A x r)
    (gate : ∀ s, Eligible42 n k x.w x.b s → GatePath87 (r s) (g s))
    (bill : Bill68 M x.F x.R x.z x.p) (st : Start n x.w x.q x.b)
    (keep : Keep45 n (floors45 n x.F) x.q k x.w x.b) (win : Win n k x.w x.q x.b) :
    Nonempty (PairCut87 n (x.j+x.z+k) M A) := by
  induction k generalizing x r g with
  | zero => exact win.elim
  | succ k ih =>
    by_cases thin : ∃ s, x.F s≤1
    · exact ⟨⟨x,k+1,r,line,rfl,bill,thin,st,win,fun s h=>⟨g s,gate s h⟩⟩⟩
    have deep (s : Side42) : 2≤x.F s := by by_contra! h; exact thin ⟨s,by omega⟩
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases rule x g k mem bill st deep keep U Q m with take|⟨f,a,g',move,next,held,proof⟩
    · exact ((all _ take).1 rfl).elim
    · let y := after87 x U Q f a
      have ur : y.w=U ∧ y.q=Q ∧ y.b=f := by cases a <;> exact ⟨rfl,rfl,rfl⟩
      have subGate (s : Side42) (h : Eligible42 n k y.w y.b s) :
          GatePath87 (mark87 n s x U a::r s) (g' s) := by
        have now : Eligible42 n k U f s := by rw [←ur.1,←ur.2.2]; exact h
        exact .step (gate s (eligibleBefore87 move h)) (proof s now)
      have tail : Win n k y.w y.q y.b := by rw [ur.1,ur.2.1,ur.2.2]; exact (all _ move.black).2
      have nextKeep : Keep45 n (floors45 n y.F) y.q k y.w y.b := by
        rw [ur.1,ur.2.1,ur.2.2]
        exact held
      have out := ih next (.step line move) subGate move.book (stateAfter87 move st) nextKeep tail
      have eq : y.j+y.z+k=x.j+x.z+(k+1) := by have h := tick87 x U Q f a; change y.j+y.z=x.j+x.z+1 at h;omega
      exact eq ▸ out

theorem runFromEntry87 {n k : ℕ} {M : R45} {I : Seat87 → (Side42 → Meter87) → Prop} {A : Seat87}
    (rule : Rule87 n M I) (mem : I A (fun _=>.empty))
    (bill : Bill68 M A.F A.R A.z A.p) (st : Start n A.w A.q A.b)
    (keep : Keep45 n (floors45 n A.F) A.q k A.w A.b) (win : Win n k A.w A.q A.b) :
    Nonempty (PairCut87 n (A.j+A.z+k) M A) :=
  playRule87 rule mem .nil (fun _ _=>.nil) bill st keep win

/-- The new relation, including priced ordinary near Queen moves,
settles with the previous paired coefficient and the actual side.
Initial clocks here are measured from the chosen funded entry. -/
theorem settleRule87 {n T : ℕ} {e m : ℤ} {M : R45} {A : Seat87} (board : 2≤n)
    (fresh : A.j=0 ∧ A.z=0 ∧ A.p=0)
    (front : ∀ s, e≤sideDist42 n s A.w) (deep : ∀ s, m≤M s)
    (c : PairCut87 n T M A) :
    37*e+22*m-77≤39*(T:ℤ) := by
  obtain ⟨s,can⟩ := hasEligible42 board c.start c.win
  obtain ⟨state,pace⟩ := c.safe s can
  obtain ⟨a,thin⟩ := c.thin
  obtain ⟨j0,z0,p0⟩ := fresh
  have counts := traceCounts87 c.line s
  rw [j0,z0,p0] at counts
  obtain ⟨j,z,p,loss⟩ := counts
  simp only [Nat.zero_add] at j z p
  have rate := pairMass86 _ (gatePairs87 pace)
  rw [gapLen86,p] at rate
  have mass := gapMass86 (c.words s) 3
  have cost := c.bill.2.2.2 a
  have fair := (c.bill.2.1 a).2
  have d := deep a
  have initial := front s
  have land := can.2
  have time := c.time
  omega

/-- The known ordinary-mount interface can be *played*, not just
relabelled: show the legal paired move, the unchanged P/R, and
the very same Keep after that reply. -/
theorem chooseOrd87 {n k : ℕ} {M : R45} {x : Seat87} {Q : P45}
    (ready : ReadyOrd86 n x.F x.w x.q x.b) (book : Bill68 M x.F x.R x.z x.p)
    (m : WMove n x.w x.q x.b x.w Q) :
    BMove n x.w Q x.b Q ∨
    ∃ f, Turn87 n M x x.w Q f .ordinary ∧ Keep45 n (floors45 n (dec68 x.F none)) Q k x.w f := by
  obtain ⟨f,rep,held⟩ := ready k Q m
  by_cases no : f≠Q
  · have ok := held.resolve_left no
    have diff : Q≠x.q := by
      intro eq
      subst Q
      rcases m with h|h
      · exact h.2.2.1.1 rfl
      · exact changed41 h.2.2.2.2 rfl
    exact Or.inr ⟨f,⟨m,rep,no,⟨rfl,diff⟩,billFree68 book⟩,ok⟩
  · have eq : f=Q := by simpa using no
    exact Or.inl (eq ▸ rep)

#print axioms playRule87
#print axioms settleRule87
#print axioms chooseOrd87
end OMA.S_oeis_a225551.SolLower87

