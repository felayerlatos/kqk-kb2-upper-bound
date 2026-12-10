module
public import L7Rail
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower8
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower7
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def trueDepth (n : ℕ) (b : P4) : ℤ :=
  min (min b.1 b.2) (min ((n:ℤ)-1-b.1) ((n:ℤ)-1-b.2))

theorem edgeIffDepth {n : ℕ} {b : P4} {m : ℤ} :
    Edge n m b ↔ m≤trueDepth n b := by
  simp only [Edge,trueDepth,le_min_iff]
  omega

private theorem edgeAlong {n : ℕ} {b f : P4} {m : ℤ}
    (ed : Edge n m b) (adj : KAdj b f) : Edge n (m-1) f := by
  simp [Edge,KAdj,abs_le] at ed adj ⊢
  omega

theorem depthStep {n : ℕ} {w q b f : P4} (r : BMove n w q b f) :
    -1≤trueDepth n b-trueDepth n f ∧ trueDepth n b-trueDepth n f≤1 := by
  have adj := r.2.1
  have e1 := edgeIffDepth.mp (edgeAlong (edgeIffDepth.mpr (le_refl (trueDepth n b))) adj)
  have rev : KAdj f b := by
    simp [KAdj,abs_le] at adj ⊢
    exact ⟨Ne.symm adj.1,by omega,by omega⟩
  have e2 := edgeIffDepth.mp (edgeAlong (edgeIffDepth.mpr (le_refl (trueDepth n f))) rev)
  omega

def unpaid (s j z : ℕ) (w b : P4) : ℤ :=
  ((s:ℤ)+2) - trueDepth (2*s+9) b - z - pathDebt (center s) w j

def endRoom (s : ℕ) (w : P4) : ℤ :=
  spread (center s) w - ((s:ℤ)+2)

theorem roundedGap (h : ℕ) :
    (3*(h:ℤ)-1) - ((5*(h:ℤ)+1)/2) = ((h:ℤ)-2)/2 ∧
      (6*(h:ℤ)-2)-5*(h:ℤ)=(h:ℤ)-2 ∧
      (6*(h:ℤ)-2)-(5*(h:ℤ)-16)=(h:ℤ)+14 := by
  omega

/-- Only an actual king move that costs no new king debt can create
    positive unpaid depth. Recovered depth and spare queen moves remain
    credits in the same ledger, rather than restarting the clock. -/
theorem unpaidStep {s j z : ℕ} {w q b W Q f : P4}
    (m : WMove (2*s+9) w q b W Q) (r : BMove (2*s+9) W Q b f) :
    let old := unpaid s j z w b
    let new := unpaid s (jStep j w W) (zStep z w W) W f
    new≤old+1 ∧
      (old<new ↔ W≠w ∧ pathDebt (center s) W (jStep j w W)=pathDebt (center s) w j ∧
        trueDepth (2*s+9) b=trueDepth (2*s+9) f+1) := by
  dsimp only
  have near := depthStep r
  rcases m with ⟨_,_,adj,_⟩|⟨eq,_⟩
  · have ne := Ne.symm adj.1
    have dr := spreadStep (A:=center s) adj
    have delta :
        unpaid s (jStep j w W) (zStep z w W) W f-unpaid s j z w b =
          trueDepth (2*s+9) b-trueDepth (2*s+9) f+
          (spread (center s) W-spread (center s) w)-1 := by
      simp only [unpaid,jStep,zStep,ne,if_false,pathDebt,Nat.cast_add,Nat.cast_one]
      omega
    have pay : pathDebt (center s) W (jStep j w W)=pathDebt (center s) w j ↔
        spread (center s) W=spread (center s) w+1 := by
      simp only [jStep,ne,if_false,pathDebt,Nat.cast_add,Nat.cast_one]
      omega
    rw [pay]
    refine ⟨by omega,⟨fun g => ⟨ne,by omega,by omega⟩,?_⟩⟩
    rintro ⟨_,eq,drop⟩
    omega
  · subst W
    have delta : unpaid s (jStep j w w) (zStep z w w) w f≤unpaid s j z w b := by
      simp only [unpaid,jStep,zStep,if_true,Nat.cast_add,Nat.cast_one]
      omega
    exact ⟨by omega,⟨fun g => (not_lt_of_ge delta g).elim,fun g => (g.1 rfl).elim⟩⟩

theorem mateRoom {s : ℕ} {w b : P4} (walk : OnBoard (2*s+9) w)
    (board : OnBoard (2*s+9) b) (face : ¬Edge (2*s+9) 1 b) (near : spread w b≤2) :
    trueDepth (2*s+9) b=0 ∧ 0≤endRoom s w ∧ endRoom s w≤2 := by
  have e0 : Edge (2*s+9) 0 b := by simpa [Edge,OnBoard] using board
  have lo := edgeIffDepth.mp e0
  have hi : ¬1≤trueDepth (2*s+9) b := fun f => face (edgeIffDepth.mpr f)
  have fit : 0≤b.1 ∧ b.1<(2*s+9:ℕ) ∧ 0≤b.2 ∧ b.2<(2*s+9:ℕ) := board
  have wfit := walk
  have x := abs_le.mp (max_le_iff.mp near).1
  have y := abs_le.mp (max_le_iff.mp near).2
  have a := abs_le.mp (le_max_left |w.1-(center s).1| |w.2-(center s).2|)
  have c := abs_le.mp (le_max_right |w.1-(center s).1| |w.2-(center s).2|)
  change -spread (center s) w≤w.1-(center s).1 ∧ w.1-(center s).1≤spread (center s) w at a
  change -spread (center s) w≤w.2-(center s).2 ∧ w.2-(center s).2≤spread (center s) w at c
  dsimp [tr] at a c
  unfold OnBoard at wfit
  unfold Edge at face
  constructor
  · omega
  · constructor
    · unfold endRoom; omega
    · unfold endRoom
      have band : spread (center s) w≤(s:ℤ)+4 := by
        simp only [spread,tr,Prod.fst,Prod.snd,max_le_iff,abs_le]
        omega
      omega

/-- Exact measured white turns, not a sum of independent DTM bounds.
    r is the actual pre-entry clock, while j,z stop before the mate. -/
theorem terminalIdentity {s r j z : ℕ} {w b : P4}
    (face : trueDepth (2*s+9) b=0) :
    ((r:ℤ)+j+z+1) + unpaid s j z w b =
      3*((s:ℤ)+4)-1 + ((r:ℤ)-((s:ℤ)+6)) + endRoom s w := by
  simp only [unpaid,face,pathDebt,endRoom]
  omega

theorem exactTarget {s r j z : ℕ} {w b : P4}
    (face : trueDepth (2*s+9) b=0) :
    3*((s:ℤ)+4)-1 ≤ (r:ℤ)+j+z+1 ↔
      unpaid s j z w b≤(r:ℤ)-((s:ℤ)+6)+endRoom s w := by
  have clock := terminalIdentity (r:=r) (j:=j) (z:=z) (w:=w) face
  omega

/-- With an actual mate from the old central defence on the same
    branch, even a constant unpaid allowance preserves the new slope.
    The allowance itself is not supplied by this algebraic interface. -/
theorem finishWithConstant {s t r T : ℕ} {B0 : P4} {c : FeeCut s t B0} {p : FeeReply c}
    (e : PaidEnd p) (prefixCost : s+6≤r) (budget : r+t≤T) {C : ℤ}
    (debt : unpaid s e.j e.z e.w e.b≤C) :
    3*((s:ℤ)+4)-1-C≤(T:ℤ) := by
  have g := realMateGeometry (by omega) e.start e.move e.check e.none
  rw [g.1] at g
  have edge := mateRoom e.start.1 e.start.2.2.1 e.trueEdge g.2.2
  have clock := terminalIdentity (r:=r) (j:=e.j) (z:=e.z) (w:=e.w) edge.1
  have spend := e.spent
  omega

private theorem fixedDepth {s k : ℕ} {w q b : P4} (p : Fixed (2*s+9) (s:ℤ) q k w b) :
    Edge (2*s+9) (s:ℤ) b := by
  cases k with | zero => exact p | succ _ => exact p.1

theorem fixedOneCredit {s k j : ℕ} {w q b : P4}
    (p : Fixed (2*s+9) (s:ℤ) q k w b) (travel : spread (center s) w≤j) :
    unpaid s j 1 w b≤1 := by
  have ed := edgeIffDepth.mp (fixedDepth p)
  unfold unpaid pathDebt
  omega

/-- One unit of unpaid allowance suffices for a first real queen move
    from any of the three entries and all following king moves before
    the next relocation. Each chosen king reply can keep the same Fixed. -/
theorem oneQueenEntry {s k : ℕ} {i : ℤ} {Q : P4}
    (reset : OddResetAt s) (lo : 2≤i) (hi : i≤4)
    (st : Start (2*s+9) (center s) (checkQ s) (tr s i 6))
    (m : WMove (2*s+9) (center s) (checkQ s) (tr s i 6) (center s) Q) :
    ∃ f, BMove (2*s+9) (center s) Q (tr s i 6) f ∧
      (f=Q ∨ Fixed (2*s+9) (s:ℤ) Q k (center s) f ∧ unpaid s 0 1 (center s) f≤1) := by
  have d : Edge (2*s+9) ((s:ℤ)+2) (tr s i 6) := by
    simp [Edge,tr]
    omega
  obtain ⟨_,_,_,ne,_⟩ := afterPlacement st m
  obtain ⟨f,r,cap|keep⟩ := reset k (m:=(s:ℤ)+2) (by omega) (by omega) d ne (legalFar st m)
  · exact ⟨f,r,Or.inl cap⟩
  · have h : Fixed (2*s+9) (s:ℤ) Q k (center s) f := by simpa using keep
    exact ⟨f,r,Or.inr ⟨h,fixedOneCredit h (by simp [spread])⟩⟩

#print axioms roundedGap
#print axioms unpaidStep
#print axioms mateRoom
#print axioms terminalIdentity
#print axioms exactTarget
#print axioms finishWithConstant
#print axioms oneQueenEntry
end OMA.S_oeis_a225551.SolLower8
