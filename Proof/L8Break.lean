module
public import L8Board
public import L7Fast
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower8
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower7
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def Hit (s j z : ℕ) (w b : P4) : Prop :=
  z=1 ∧ pathDebt (center s) w j=0 ∧ trueDepth (2*s+9) b=s

theorem hitHasUnpaid {s j z : ℕ} {w b : P4} (h : Hit s j z w b) :
    unpaid s j z w b=1 := by
  obtain ⟨rfl,p,g⟩ := h
  simp only [unpaid,p,g,Nat.cast_one]
  omega

/-- A White forcing tree for an unpaid prefix, NOT a mating tree.
    A live noncapture reply is required and every legal reply is covered. -/
def ForcesLoss (s : ℕ) : ℕ → ℕ → ℕ → P4 → P4 → P4 → Prop
  | 0,j,z,w,_,b => Hit s j z w b
  | r+1,j,z,w,q,b => Hit s j z w b ∨ ∃ W Q,
      WMove (2*s+9) w q b W Q ∧ (∃ f, BMove (2*s+9) W Q b f) ∧
      ∀ f, BMove (2*s+9) W Q b f → f≠Q ∧
        ForcesLoss s r (jStep j w W) (zStep z w W) W Q f

inductive Probe where
  | done
  | choose (w q : P4) (kids : List (P4 × Probe))

def doneOK (j z : ℕ) (w b : P4) : Bool :=
    decide (z=1 ∧ pathDebt (4,4) w j=0 ∧ trueDepth 9 b=0)

def checkProbe : ℕ → ℕ → ℕ → P4 → P4 → P4 → Probe → Bool
  | _,j,z,w,_,b,.done => doneOK j z w b
  | 0,_,_,_,_,_,.choose .. => false
  | r+1,j,z,w,q,b,.choose W Q kids =>
      let rs := localReplies W Q b
      StraightTurn.whiteOK winBox w q b W Q && intSeat b && !rs.isEmpty &&
      rs.all (fun f => decide (f≠Q) && kids.any (fun (p,c) => decide (f=p) &&
        checkProbe r (jStep j w W) (zStep z w W) W Q f c))

private theorem checkDone {s j z : ℕ} {w b : P4} (ok : doneOK j z w b=true) :
    Hit s j z (place s w) (place s b) := by
  simp only [doneOK,decide_eq_true_eq] at ok
  obtain ⟨a,c,d⟩ := ok
  exact ⟨a,by simpa only [shiftedDebt] using c,by simp [translatedDepth,d]⟩

theorem checkSound (s fuel : ℕ) {j z : ℕ} {w q b : P4} {p : Probe}
    (ok : checkProbe fuel j z w q b p=true) :
    ForcesLoss s fuel j z (place s w) (place s q) (place s b) := by
  induction fuel generalizing j z w q b p with
  | zero =>
    cases p with
    | done => exact checkDone ok
    | choose W Q ks => simp [checkProbe] at ok
  | succ r ih =>
    cases p with
    | done => exact Or.inl (checkDone ok)
    | choose W Q ks =>
      simp only [checkProbe,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨mov,fit⟩,live⟩,all⟩ := ok
      refine Or.inr ⟨place s W,place s Q,whiteRel mov,?_,?_⟩
      · have nz : localReplies W Q b≠[] := by simpa using live
        obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ nz
        exact ⟨place s f,(sameReplies fit).mpr ⟨f,mem,rfl⟩⟩
      · intro f rf
        obtain ⟨F,mem,rfl⟩ := (sameReplies fit).mp rf
        have got := all F mem
        simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at got
        obtain ⟨nc,⟨⟨p,c⟩,_,_,cert⟩⟩ := got
        refine ⟨fun eq => nc (placeEq.mp eq),?_⟩
        simpa only [jStep,zStep,placeEq] using ih cert

def westPair (W : P4) : Probe :=
  .choose W (3,5) [((0,6),.done),((0,7),.done)]

def northPair (W : P4) : Probe :=
  .choose W (3,5) [((1,8),.done),((2,8),.done)]

def common27 : Probe :=
  .choose (4,5) (3,5) [((1,6),westPair (3,6)),((1,8),.done),((2,8),.done)]

def breach2 : Probe :=
  .choose (4,4) (3,5)
    [((1,6),.choose (3,4) (3,5) [((0,6),.done),((0,7),.done),((2,7),northPair (2,5))]),
     ((2,7),common27)]

def breach3 : Probe :=
  .choose (4,4) (3,5)
    [((2,7),common27),((4,7),.choose (4,5) (3,5) [((4,8),.done),((5,8),.done)])]

def breach4 : Probe :=
  .choose (4,4) (4,5)
    [((3,7),.choose (3,5) (4,5) [((2,8),.done),((3,8),.done)]),
     ((5,7),.choose (5,5) (4,5) [((5,8),.done),((6,8),.done)])]

set_option maxRecDepth 1024 in
theorem twoTurnBreak (s : ℕ) : ForcesLoss s 2 0 0 (center s) (checkQ s) (tr s 4 6) :=
  checkSound s 2 (w:=(4,4)) (q:=(6,5)) (b:=(4,6)) (p:=breach4) (by decide)

set_option maxRecDepth 1024 in
theorem allCentralBreak {s : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    ForcesLoss s 3 0 0 (center s) (checkQ s) (tr s i 6) := by
  have f : i=2 ∨ i=3 ∨ i=4 := by omega
  rcases f with rfl|rfl|rfl
  · exact checkSound s 3 (w:=(4,4)) (q:=(6,5)) (b:=(2,6)) (p:=breach2) (by decide)
  · exact checkSound s 3 (w:=(4,4)) (q:=(6,5)) (b:=(3,6)) (p:=breach3) (by decide)
  · exact checkSound s 3 (w:=(4,4)) (q:=(6,5)) (b:=(4,6)) (p:=breach4) (by decide)

theorem reachableBreak {s : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    Played (2*s+9) (s+5) rootW rootQ (rootB s) (center s) (checkQ s) (tr s i 6) ∧
      ForcesLoss s 3 0 0 (center s) (checkQ s) (tr s i 6) :=
  ⟨fastArrival lo hi,allCentralBreak lo hi⟩

/-- With an actual first black reply available, no White opening turn
    from these entries forces a positive unpaid balance immediately. -/
theorem firstStepGuard {s : ℕ} {i : ℤ} {W Q : P4} (lo : 2≤i) (hi : i≤4)
    (m : WMove (2*s+9) (center s) (checkQ s) (tr s i 6) W Q)
    (live : ∃ f, BMove (2*s+9) W Q (tr s i 6) f) :
    ∃ f, BMove (2*s+9) W Q (tr s i 6) f ∧ (f=Q ∨
      unpaid s (jStep 0 (center s) W) (zStep 0 (center s) W) W f≤0) := by
  have orig := m
  rcases m with ⟨eq,_,adj,_⟩|⟨rfl,_⟩
  · subst Q
    have rad : spread (center s) W=1 := by
      have hk := spreadStep (A:=center s) adj
      have old : spread (center s) (center s)=0 := by simp [spread]
      rw [old] at hk
      by_contra fail
      have zero : spread (center s) W≤0 := by omega
      have tests := max_le_iff.mp
        (show max |W.1-(center s).1| |W.2-(center s).2|≤0 from zero)
      have tx := abs_le.mp tests.1
      have ty := abs_le.mp tests.2
      have eqW : center s=W := Prod.ext (by omega) (by omega)
      exact adj.1 eqW
    obtain ⟨f,r,nc,next⟩ := freeGuardStep (n:=2*s+9) (s:=(s:ℤ)) (j:=0) (by omega) (by omega)
      (.root lo hi) orig (by simpa using rad)
    have deep := edgeIffDepth.mp (freeGuardDepth (n:=2*s+9) (by omega) next).1
    refine ⟨f,r,Or.inr ?_⟩
    simp only [unpaid,jStep,zStep,Ne.symm adj.1,if_false,pathDebt,rad,Nat.cast_one,Nat.cast_zero]
    omega
  · obtain ⟨f,r⟩ := live
    have ed : Edge (2*s+9) ((s:ℤ)+2) (tr s i 6) := by
      simp [Edge,tr]
      omega
    have deep := edgeIffDepth.mp ed
    have step := depthStep r
    exact ⟨f,r,Or.inr (by simp [unpaid,jStep,zStep,pathDebt,spread]; omega)⟩

#print axioms checkSound
#print axioms twoTurnBreak
#print axioms allCentralBreak
#print axioms reachableBreak
#print axioms firstStepGuard
end OMA.S_oeis_a225551.SolLower8
