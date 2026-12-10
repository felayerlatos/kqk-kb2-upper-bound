module
public import L12Rear
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false

/-- A live fence that has not spent the earlier banked king unit.
    The spare unit must not be counted again after a move uses it. -/
structure Charged (s : ℕ) (F : Frame4 (N s)) (H C m : ℤ) (j z : ℕ) (w q b : P) : Prop where
  fence : Fence s F H C m j z w q b
  reserve : (s:ℤ)+2-m-z≤C
  credit : 1≤pathDebt (center s) w j

/-- Keep one paid king unit available even if White relocates the
    queen repeatedly before the crossing. -/
theorem chargedWithin {s l j z : ℕ} {F : Frame4 (N s)} {H C m : ℤ} {w q b W Q : P}
    (p : Charged s F H C m j z w q b) (pos : 0<m)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j z w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W Q) (stay : H+2≤(F.toFun W).2) :
    ∃ f, BMove (N s) W Q b f ∧ (f=Q ∨
      Charged s F H C (if W=w then m-1 else m) (jStep j w W) (zStep z w W) W Q f ∧
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) (jStep j w W) (zStep z w W) W Q f) := by
  obtain ⟨f,r,h|a⟩ := fenceStep p.fence pos st mv stay
  · exact ⟨f,r,Or.inl h⟩
  · have ne : f≠Q := by intro h;subst f;exact a.pair.choose_spec.2.2.1 (Or.inl rfl)
    have reserve := p.reserve
    have bank := p.credit
    have one := (paidLineCredits
      (PaidLine.step (PaidLine.nil (s:=s) (J:=j) (Z:=z) (A:=w) (Q0:=q) (O:=b)) mv r ne)).2
    refine ⟨f,r,Or.inr ⟨⟨a,?_,by omega⟩,PaidLine.step hist mv r ne⟩⟩
    by_cases eq : W=w <;> simp [zStep,eq] <;> omega

/-- Spend that unit at the actual first King crossing. The returned
    fence is no longer labelled Charged, avoiding double spending. -/
theorem chargedCross {s j z : ℕ} {F : Frame4 (N s)} {H C m : ℤ} {w q b W : P}
    (p : Charged s F H C m j z w q b) (pos : 0<m)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W q) :
    ∃ f, BMove (N s) W q b f ∧ (f=q ∨ ∃ a : Axis4,
      Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun b).2 C (m-1) (j+1) z W q f) := by
  have plus := spreadStep (A:=center s) (sameQueenKing mv).1
  have debt := p.credit
  have reserve := p.reserve
  apply hingeFromFence p.fence pos st mv
  unfold Bill pathDebt at *
  omega

/-- Strategy choice for ALL paid times and ALL late geodesic times
    at the upper old seat. For a low-first cycle the uncharged,
    early exceptional times are therefore reduced to one and three
    king moves (J=3 or J=5), not a growing list of wait lengths. -/
theorem highSecondReady {s j l : ℕ} {w q Q : P}
    (big : 1≤s) (when : 1≤pathDebt (center s) w j ∨ 6≤j)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j 2 w q (PHigh s))
    (st : Start (N s) w q (PHigh s)) (mv : WMove (N s) w q (PHigh s) w Q) :
    ∃ f, BMove (N s) w Q (PHigh s) f ∧ (f=Q ∨
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) j 3 w Q f ∧
      (Rear s ((PHigh s).2) 0 ((s:ℤ)-1) j 3 w Q f ∨
       ∃ a : Axis4, Charged s (coreFrame (N s) a) ((coreFrame (N s) a).toFun (PHigh s)).2
         0 ((s:ℤ)-1) j 3 w Q f)) := by
  have deep : Edge (N s) (s:ℤ) (PHigh s) := by simp [Edge,N,tr];omega
  have start : pathDebt (center s) (W0 s) 2=0 := by rw [shiftedDebt];decide
  have led := (paidLineCredits hist).2
  by_cases paid : 1≤pathDebt (center s) w j
  · have bill : Bill s j 3 w 0 ((s:ℤ)-1) := by unfold Bill;omega
    obtain ⟨f,r,h|⟨a,g⟩⟩ := hinge st mv deep (by omega) (by unfold N;omega) bill
    · exact ⟨f,r,Or.inl h⟩
    · have ne : f≠Q := by intro x;subst f;exact g.pair.choose_spec.2.2.1 (Or.inl rfl)
      have line := PaidLine.step hist mv r ne
      exact ⟨f,r,Or.inr ⟨by simpa [jStep,zStep] using line,Or.inr ⟨a,g,by omega,paid⟩⟩⟩
  · have zero : pathDebt (center s) w j=0 := by omega
    have up := bankGeodesicNorth hist zero
    have gap : (PHigh s).2+2≤w.2 := by simp [tr];omega
    obtain ⟨f,r,h|⟨g,line⟩⟩ := rearAfterQueen big deep gap hist st mv
    · exact ⟨f,r,Or.inl h⟩
    · exact ⟨f,r,Or.inr ⟨line,Or.inl g⟩⟩

#print axioms chargedWithin
#print axioms chargedCross
#print axioms highSecondReady
end OMA.S_oeis_a225551.SolLower12
