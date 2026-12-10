module
public import L11Lane
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false

/-- Two adjacent seats in a column of the relative five-row strip. -/
def Stripe (q : P) (x : ℤ) : Prop :=
  ∃ y : ℤ, -2≤y ∧ y≤1 ∧ ¬DefenseLine q (x,y) ∧ ¬DefenseLine q (x,y+1)

private theorem mustHit {q : P} {x : ℤ} (no : ¬Stripe q x)
    (r : ℤ) (lo : -2≤r) (hi : r≤1) :
    DefenseLine q (x,r) ∨ DefenseLine q (x,r+1) := by
  by_cases h : DefenseLine q (x,r)
  · exact Or.inl h
  · right
    by_contra nh
    exact no ⟨r,lo,hi,h,nh⟩

private def bx : List ℤ := [-4,-3,-2,-1,0,1,2,3,4]
private def bys : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]
private def rayB (q b : P) : Bool :=
  decide (q.1=b.1 ∨ q.2=b.2 ∨ q.1-q.2=b.1-b.2 ∨ q.1+q.2=b.1+b.2)
private def stripeB (q : P) (x : ℤ) : Bool :=
  ([-2,-1,0,1] : List ℤ).any (fun y => !rayB q (x,y) && !rayB q (x,y+1))

private theorem stripeOkay {q : P} {x : ℤ} (t : stripeB q x=true) : Stripe q x := by
  simp only [stripeB,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    rayB,decide_eq_false_iff_not] at t
  obtain ⟨y,mem,g,h⟩ := t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact ⟨y,by omega,by omega,g,h⟩

private theorem laneTable :
    bx.all (fun x => bys.all (fun y =>
      stripeB (x,y) (-1) || stripeB (x,y) 0 ||
      decide ((x,y)=(-2,0) ∨ (x,y)=(-1,0) ∨ (x,y)=(0,0) ∨ (x,y)=(1,0))))=true := by decide

/-- Apart from four exact spoilers, one of the two columns offers an
    adjacent pair. The window in laneTable is derived symbolically from
    the minimum transverse gap between the two disjoint hit intervals. -/
theorem twoColumns (q : P) :
    Stripe q (-1) ∨ Stripe q 0 ∨ q=(-2,0) ∨ q=(-1,0) ∨ q=(0,0) ∨ q=(1,0) := by
  by_cases a : Stripe q (-1)
  · exact Or.inl a
  · by_cases b : Stripe q 0
    · exact Or.inr (Or.inl b)
    · by_cases left : q.1=(-1)
      · have h := mustHit b (-2) (by decide) (by decide)
        have i := mustHit b 1 (by decide) (by decide)
        simp [DefenseLine,left] at h i
        have eq : q=(-1,0) := by rw [Prod.ext_iff]; simp [left]; omega
        exact Or.inr (Or.inr (Or.inr (Or.inl eq)))
      · by_cases mid : q.1=0
        · have h := mustHit a (-2) (by decide) (by decide)
          have i := mustHit a 1 (by decide) (by decide)
          simp [DefenseLine,mid] at h i
          have eq : q=(0,0) := by rw [Prod.ext_iff]; simp [mid]; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl eq))))
        · have h := mustHit b (-2) (by decide) (by decide)
          have i := mustHit b 1 (by decide) (by decide)
          simp [DefenseLine,mid] at h i
          have xlim : -4≤q.1 ∧ q.1≤4 := by omega
          have ylim : -6≤q.2 ∧ q.2≤6 := by omega
          have memx : q.1∈bx := by simp [bx]; omega
          have memy : q.2∈bys := by simp [bys]; omega
          have chart := laneTable
          simp only [List.all_eq_true] at chart
          have valid := chart _ memx _ memy
          simp only [Bool.or_eq_true,decide_eq_true_eq] at valid
          rcases valid with (bad|bad)|four
          · exact (a (stripeOkay bad)).elim
          · exact (b (stripeOkay bad)).elim
          · exact Or.inr (Or.inr four)

#print axioms twoColumns
end OMA.S_oeis_a225551.SolLower11
