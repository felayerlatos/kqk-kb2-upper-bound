module
public import L12Choice
public import L12Rear
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [south,coreFrame,Frame4.identity,N,tr,OnBoard,Edge,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- The same elbow works for more than one first-queen ray. Both
    candidate partners on row six have the same required depth. -/
structure Elbow (p : P) : Prop where
  upper : ¬DefenseLine p (2,8)
  middle : ¬DefenseLine p (2,7)
  lower : ¬DefenseLine p (3,6)
  partner : ∃ x : ℤ, (x=2 ∨ x=4) ∧ ¬DefenseLine p (x,6)

theorem elbowOneFive : Elbow (1,5) := by
  exact ⟨by unfold DefenseLine;decide,by unfold DefenseLine;decide,
    by unfold DefenseLine;decide,4,Or.inr rfl,by unfold DefenseLine;decide⟩

theorem elbowFourTwo : Elbow (4,2) := by
  exact ⟨by unfold DefenseLine;decide,by unfold DefenseLine;decide,
    by unfold DefenseLine;decide,2,Or.inl rfl,by unfold DefenseLine;decide⟩

abbrev DN (s : ℕ) := place s (2,8)
abbrev DM (s : ℕ) := place s (2,7)
abbrev DL (s : ℕ) := place s (3,6)
abbrev DW (s : ℕ) := place s (4,7)

theorem selectElbow {s : ℕ} {p : P} (openSeats : Elbow p)
    (qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p)) :
    BMove (N s) (W0 s) (place s p) (B0 s) (DN s) ∧
    PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 1 2 2 (W0 s) (place s p) (DN s) := by
  have off := liftOff (s:=s) openSeats.upper
  have r : BMove (N s) (W0 s) (place s p) (B0 s) (DN s) :=
    replyOffRay (by geo) (by geo) (by geo) off
  have ne : DN s≠place s p := by
    intro e
    change ¬DefenseLine (place s p) (DN s) at off
    rw [e] at off
    exact off (Or.inl rfl)
  have tr := PaidLine.step (PaidLine.nil (s:=s) (J:=2) (Z:=1) (A:=W0 s)
    (Q0:=Q0 s) (O:=B0 s)) qm r ne
  exact ⟨r,by simpa [jStep,zStep] using tr⟩

private theorem firstShape {s : ℕ} {p U : P}
    (m : WMove (N s) (W0 s) (place s p) (DN s) U (place s p))
    (zero : pathDebt (center s) U 3=0) : U=DW s := by
  have a := sameQueenKing m
  have k := a.1
  simp [KAdj,abs_le,tr] at k
  have by7 : U.2=(s:ℤ)+7 := by
    by_contra fail
    have bound : spread (center s) U≤2 := by
      simp [spread,tr,max_le_iff,abs_le]
      omega
    unfold pathDebt at zero
    omega
  have bad := a.2.2
  simp [KAdj,abs_le,tr,Prod.ext_iff,by7] at bad ⊢
  omega

private theorem secondShape {s : ℕ} {p U : P}
    (m : WMove (N s) (DW s) (place s p) (DM s) U (place s p))
    (zero : pathDebt (center s) U 4=0) :
    ((s:ℤ)+4≤U.1 ∧ U.1≤(s:ℤ)+5) ∧ U.2=(s:ℤ)+8 := by
  have a := sameQueenKing m
  have k := a.1
  simp [KAdj,abs_le,tr] at k
  have by8 : U.2=(s:ℤ)+8 := by
    by_contra fail
    have bound : spread (center s) U≤3 := by
      simp [spread,tr,max_le_iff,abs_le]
      omega
    unfold pathDebt at zero
    omega
  have bad := a.2.2
  simp [KAdj,abs_le,tr,Prod.ext_iff,by8] at bad ⊢
  omega

private theorem earlyCredit {s j : ℕ} {w q b W : P}
    (m : WMove (N s) w q b W q) (hold : 0≤pathDebt (center s) w j) :
    0≤pathDebt (center s) W (j+1) := by
  have h := spreadStep (A:=center s) (sameQueenKing m).1
  unfold pathDebt at *
  omega

/-- Alternate endpoint for a move that already paid a real unit. -/
def EarlyTurn (s J Z : ℕ) (w q b : P) : Prop :=
  ∃ a : Axis4, ∃ H : ℤ, Fence s (coreFrame (N s) a) H 0 ((s:ℤ)-1) J Z w q b

theorem elbowFirstKing {s : ℕ} {p U : P} (big : 1≤s) (openSeats : Elbow p)
    (st : Start (N s) (W0 s) (place s p) (DN s))
    (m : WMove (N s) (W0 s) (place s p) (DN s) U (place s p)) :
    ∃ f, BMove (N s) U (place s p) (DN s) f ∧
      (f=place s p ∨ (U=DW s ∧ f=DM s) ∨ EarlyTurn s 3 2 U (place s p) f) := by
  have credit : 0≤pathDebt (center s) U 3 := earlyCredit (j:=2) m (by rw [shiftedDebt];decide)
  by_cases paid : 1≤pathDebt (center s) U 3
  · have bill : Bill s 3 2 U 0 ((s:ℤ)-1) := by unfold Bill;omega
    obtain ⟨f,r,cap|⟨a,g⟩⟩ := hinge st m (m:=(s:ℤ)) (by geo) (by omega) (by unfold N;omega) bill
    · exact ⟨f,r,Or.inl cap⟩
    · exact ⟨f,r,Or.inr (Or.inr ⟨a,_,g⟩)⟩
  · have pos : U=DW s := firstShape m (by omega)
    subst U
    exact ⟨_,replyOffRay (by geo) (by geo) (by geo) (liftOff openSeats.middle),
      Or.inr (Or.inl ⟨rfl,rfl⟩)⟩

/-- The common geometry right after the second zero-debt king. -/
theorem elbowRear {s : ℕ} {p U : P} (openSeats : Elbow p)
    (m : WMove (N s) (DW s) (place s p) (DM s) U (place s p))
    (zero : pathDebt (center s) U 4=0) :
    BMove (N s) U (place s p) (DM s) (DL s) ∧
      Rear s ((s:ℤ)+6) 0 (s:ℤ) 4 2 U (place s p) (DL s) ∧ |U.1-((s:ℤ)+4)|≤2 := by
  obtain ⟨x,y⟩ := secondShape m zero
  obtain ⟨a,which,good⟩ := openSeats.partner
  refine ⟨replyOffRay (by geo) (by geo) (by geo) (liftOff openSeats.lower),
    ⟨⟨by omega,by omega,?_,by geo,by omega⟩,by omega,by omega⟩,?_⟩
  · change Pair (N s) (s:ℤ) ((s:ℤ)+6) (place s p) (DL s)
    exact ⟨place s (a,6),by geo,by geo,liftOff openSeats.lower,by geo,by geo,by geo,liftOff good⟩
  · rw [abs_le]
    omega

/-- Tie the actual early choices and the rear ledger to the same
    three-round PaidLine from the bank, not just separate witnesses. -/
theorem elbowPaidSequence {s : ℕ} {p U V : P} (openSeats : Elbow p)
    (qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p))
    (m1 : WMove (N s) (W0 s) (place s p) (DN s) U (place s p))
    (z1 : pathDebt (center s) U 3=0)
    (m2 : WMove (N s) U (place s p) (DM s) V (place s p))
    (z2 : pathDebt (center s) V 4=0) :
    PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 3 4 2 V (place s p) (DL s) ∧
      Rear s ((s:ℤ)+6) 0 (s:ℤ) 4 2 V (place s p) (DL s) ∧ |V.1-((s:ℤ)+4)|≤2 := by
  obtain rfl := firstShape m1 z1
  have r1 : BMove (N s) (DW s) (place s p) (DN s) (DM s) :=
    replyOffRay (by geo) (by geo) (by geo) (liftOff openSeats.middle)
  have neh : DM s≠place s p := by
    intro e
    have a := placeEq.mp e
    rw [←a] at openSeats
    exact openSeats.middle (Or.inl rfl)
  have nel : DL s≠place s p := by
    intro e
    have a := placeEq.mp e
    rw [←a] at openSeats
    exact openSeats.lower (Or.inl rfl)
  obtain ⟨r2,gate,slack⟩ := elbowRear openSeats m2 z2
  have line1 := PaidLine.step (selectElbow openSeats qm).2 m1 r1 neh
  have line2 := PaidLine.step line1 m2 r2 nel
  refine ⟨?_,gate,slack⟩
  have d1 := Ne.symm (sameQueenKing m1).1.1
  have d2 := Ne.symm (sameQueenKing m2).1.1
  simpa [jStep,zStep,d1,d2] using line2

/-- The second geodesic king reaches a rear pair with no reduction
    of the old depth. An off-geodesic king is handled on its own
    paid hinge, not by pretending it made the same move. -/
theorem elbowSecondKing {s : ℕ} {p U : P} (big : 1≤s) (openSeats : Elbow p)
    (st : Start (N s) (DW s) (place s p) (DM s))
    (m : WMove (N s) (DW s) (place s p) (DM s) U (place s p)) :
    ∃ f, BMove (N s) U (place s p) (DM s) f ∧
      (f=place s p ∨ (Rear s ((s:ℤ)+6) 0 (s:ℤ) 4 2 U (place s p) f ∧
        |U.1-((s:ℤ)+4)|≤2) ∨ EarlyTurn s 4 2 U (place s p) f) := by
  have credit : 0≤pathDebt (center s) U 4 := earlyCredit (j:=3) m (by rw [shiftedDebt];decide)
  by_cases paid : 1≤pathDebt (center s) U 4
  · have bill : Bill s 4 2 U 0 ((s:ℤ)-1) := by unfold Bill;omega
    obtain ⟨f,r,cap|⟨a,g⟩⟩ := hinge st m (m:=(s:ℤ)) (by geo) (by omega) (by unfold N;omega) bill
    · exact ⟨f,r,Or.inl cap⟩
    · exact ⟨f,r,Or.inr (Or.inr ⟨a,_,g⟩)⟩
  · obtain ⟨r,g,h⟩ := elbowRear openSeats m (by omega)
    exact ⟨DL s,r,Or.inr (Or.inl ⟨g,h⟩)⟩

/-- Horizontal slack relative to A survives every actual move,
    including another queen. Thus the rear phase reached by the
    two-king elbow can use the two-unit reverse refund later too. -/
theorem carrySlack {s j : ℕ} {w q b W Q : P}
    (p : |w.1-((s:ℤ)+4)|≤(j:ℤ)-2)
    (move : WMove (N s) w q b W Q) :
    |W.1-((s:ℤ)+4)|≤((jStep j w W : ℕ):ℤ)-2 := by
  rcases move with ⟨rfl,_,adj,_,_⟩|⟨rfl,_⟩
  · have ne := Ne.symm adj.1
    simp only [jStep,ne,if_false,Nat.cast_add,Nat.cast_one]
    simp [KAdj,abs_le] at adj p ⊢
    omega
  · simpa [jStep] using p

/-- At either early elbow position all queen moves can be
    answered at the correct immediate bank clock. This does not
    falsely identify the resulting fence with the late rear phase. -/
theorem elbowEarlyQueen {s l j : ℕ} {w q b Q : P} (pos : 1≤s)
    (g : Edge (N s) (s:ℤ) b)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j 2 w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b w Q) :
    ∃ f, BMove (N s) w Q b f ∧ (f=Q ∨ EarlyTurn s j 3 w Q f ∧
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) j 3 w Q f) := by
  have old := (paidLineCredits hist).2
  have init : pathDebt (center s) (W0 s) 2=0 := by rw [shiftedDebt];decide
  have bill : Bill s j 3 w 0 ((s:ℤ)-1) := by unfold Bill;omega
  obtain ⟨f,r,h|⟨a,g⟩⟩ := hinge st mv g (by omega) (by unfold N;omega) bill
  · exact ⟨f,r,Or.inl h⟩
  · have ne : f≠Q := by intro e;subst f;exact g.pair.choose_spec.2.2.1 (Or.inl rfl)
    have cont := PaidLine.step hist mv r ne
    exact ⟨f,r,Or.inr ⟨⟨a,_,g⟩,by simpa [jStep,zStep] using cont⟩⟩

#print axioms selectElbow
#print axioms elbowPaidSequence
#print axioms elbowFirstKing
#print axioms elbowSecondKing
#print axioms carrySlack
#print axioms elbowEarlyQueen
end OMA.S_oeis_a225551.SolLower12
