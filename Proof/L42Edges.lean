import L41Excess

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower39 SolLower40 SolLower41
open private mateEdge from L6Ledger
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

inductive Side42 where
  | west | east | south | north
  deriving DecidableEq

def sideDist42 (n : ℕ) (a : Side42) (p : P41) : ℤ :=
  match a with
  | .west => p.1
  | .east => (n:ℤ)-1-p.1
  | .south => p.2
  | .north => (n:ℤ)-1-p.2

abbrev publicRoot42 (n : ℕ) : P41 :=
  ((((n+1)/2:ℕ):ℤ),(((n+1)/2:ℕ):ℤ))

theorem candidateCoordinates42 (n : ℕ) (odd : n%2=1) :
    fixedBlack39 n=publicRoot42 n := by
  simp [fixedBlack39,publicRoot42,Prod.ext_iff] <;> omega

theorem sameRootWin42 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    Win n (5*(n/2)-3) (0,0) (1,0) (publicRoot42 n) := by
  rw [←candidateCoordinates42 n odd]
  exact rootWin40 n size odd

theorem kingSide42 {n : ℕ} {u v : P41} (s : Side42) (m : KAdj u v) :
    |sideDist42 n s u-sideDist42 n s v|≤1 := by
  cases s <;> simp [sideDist42,KAdj,abs_le] at m ⊢ <;> omega

theorem whiteSide42 {n : ℕ} {w q b U Q : P41} (s : Side42) (m : WMove n w q b U Q) :
    sideDist42 n s w-1≤sideDist42 n s U := by
  rcases m with king|queen
  · have near := (abs_le.mp (kingSide42 (n:=n) s king.2.2.1)).2
    omega
  · rw [queen.1]
    omega

/-- Actual King steps classified by their signed progress along one
fixed edge. Queen steps increment none of the three counters. -/
theorem sideCounts42 {n j z c : ℕ} {last : Bool} {A P C w q b : P41}
    (path : Tape41 n A P C j z c last w q b) (s : Side42) :
    ∃ F S R : ℕ, F+S+R=j ∧
      (F:ℤ)-R=sideDist42 n s A-sideDist42 n s w ∧
      (S:ℤ)+2*(R:ℤ)=(j:ℤ)+sideDist42 n s w-sideDist42 n s A := by
  induction path with
  | nil => exact ⟨0,0,0,by simp,by simp,by simp⟩
  | @king j0 z0 c0 last0 w0 q0 b0 U f _ mv rep nc ih =>
    obtain ⟨F,S,R,time,net,loss⟩ := ih
    rcases mv with king|queen
    · have step := abs_le.mp (kingSide42 (n:=n) s king.2.2.1)
      by_cases fwd : sideDist42 n s w0=sideDist42 n s U+1
      · exact ⟨F+1,S,R,by omega,by omega,by omega⟩
      by_cases flat : sideDist42 n s w0=sideDist42 n s U
      · exact ⟨F,S+1,R,by omega,by omega,by omega⟩
      · exact ⟨F,S,R+1,by omega,by omega,by omega⟩
    · have e := queen.1
      exact ⟨F,S+1,R,by omega,by simpa only [e] using net,by rw [e];omega⟩
  | queen _ _ _ _ _ ih => exact ih

/-- These conditions are necessary, not sufficient, for this edge
to be used by a mate within the given clock. -/
def Eligible42 (n k : ℕ) (w b : P41) (s : Side42) : Prop :=
  sideDist42 n s b<(k:ℤ) ∧ sideDist42 n s w≤(k:ℤ)+1

theorem eligibleBack42 {n k : ℕ} {w q b U Q f : P41} {s : Side42}
    (m : WMove n w q b U Q) (rep : BMove n U Q b f)
    (can : Eligible42 n k U f s) : Eligible42 n (k+1) w b s := by
  have wstep := whiteSide42 s m
  have bstep := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
  unfold Eligible42 at *
  omega

theorem hasEligible42 {n k : ℕ} {w q b : P41}
    (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b) :
    ∃ s, Eligible42 n k w b s := by
  induction k generalizing w q b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,live,all⟩ := win
    by_cases next : ∃ f, BMove n U Q b f
    · obtain ⟨f,rr⟩ := next
      obtain ⟨nc,tail⟩ := all f rr
      obtain ⟨s,h⟩ := ih (stepStart st m rr nc) tail
      exact ⟨s,eligibleBack42 m rr h⟩
    · have check := live.resolve_right next
      have wall := mateEdge st m check next
      obtain ⟨same,_,close⟩ := realMateGeometry nn st m check next
      subst U
      have ob := st.2.2.1
      have one : b.1=0 ∨ b.1=(n:ℤ)-1 ∨ b.2=0 ∨ b.2=(n:ℤ)-1 := by
        simp [Edge,OnBoard] at wall ob
        omega
      simp [spread,max_le_iff,abs_le] at close
      rcases one with L|R|D|U
      · exact ⟨.west,by simp [Eligible42,sideDist42];omega⟩
      · exact ⟨.east,by simp [Eligible42,sideDist42];omega⟩
      · exact ⟨.south,by simp [Eligible42,sideDist42];omega⟩
      · exact ⟨.north,by simp [Eligible42,sideDist42];omega⟩

/-- A white approach floor only on the still viable finish edges.
Eliminated sides need not be tested again after replies. -/
def Approach42 (n k : ℕ) (e : ℤ) (w b : P41) : Prop :=
  ∀ s, Eligible42 n k w b s → e≤sideDist42 n s w

theorem afterKingApproach42 {n k : ℕ} {e : ℤ} {w q b U f : P41}
    (h : Approach42 n (k+1) e w b) (m : WMove n w q b U q)
    (rep : BMove n U q b f) : Approach42 n k (e-1) U f := by
  intro s can
  have old := h s (eligibleBack42 m rep can)
  have sp := whiteSide42 s m
  omega

theorem afterQueenApproach42 {n k : ℕ} {e : ℤ} {w q b Q f : P41}
    (h : Approach42 n (k+1) e w b) (m : WMove n w q b w Q)
    (rep : BMove n w Q b f) : Approach42 n k e w f :=
  fun s can => h s (eligibleBack42 m rep can)

theorem approachEnd42 {n k : ℕ} {e : ℤ} {w q b : P41}
    (nn : 2≤n) (st : Start n w q b) (h : Approach42 n k e w b) (win : Win n k w q b) :
    e≤(k:ℤ)+1 := by
  obtain ⟨s,hs⟩ := hasEligible42 nn st win
  exact le_trans (h s hs) hs.2

#check sameRootWin42
#print axioms candidateCoordinates42
#print axioms sideCounts42
#print axioms hasEligible42
#print axioms afterQueenApproach42
end OMA.S_oeis_a225551.SolLower42
