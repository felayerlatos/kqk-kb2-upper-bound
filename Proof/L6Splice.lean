module
public import L5Clock
public import L4Room
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower6
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- As in lower5, but with the exact residual winning budget and all the
    continuations of the actual, already selected, first costly move. -/
structure FeeCut (s T : ℕ) (B0 : P4) where
  j : ℕ
  k : ℕ
  w : P4
  b : P4
  W : P4
  Q : P4
  hist : FreeLine s B0 j w b
  guard : FreeGuard s j w b
  travel : spread (center s) w=j
  start : Start (2*s+9) w (checkQ s) b
  move : WMove (2*s+9) w (checkQ s) b W Q
  time : j+1+k=T
  fee : (W=w ∧ Q≠checkQ s) ∨ (Q=checkQ s ∧ 0<pathDebt (center s) W (j+1))
  all : ∀ f, BMove (2*s+9) W Q b f → f≠Q ∧ Win (2*s+9) k W Q f

private theorem pickFee {s j k : ℕ} {w b B0 : P4}
    (hist : FreeLine s B0 j w b) (guard : FreeGuard s j w b)
    (travel : spread (center s) w=j) (st : Start (2*s+9) w (checkQ s) b)
    (win : Win (2*s+9) k w (checkQ s) b) :
    Nonempty (FeeCut s (j+k) B0) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨W,Q,m,_,all⟩ := win
    have orig := m
    rcases m with ⟨eq,_,adj,_⟩|⟨eq,_⟩
    · subst Q
      by_cases free : spread (center s) W=(j:ℤ)+1
      · obtain ⟨f,r,cap,g⟩ := freeGuardStep (n:=2*s+9) (by omega) (by omega) guard orig free
        have out := ih (.step hist orig r cap free g) g (by simpa using free)
          (stepStart st orig r cap) (all f r).2
        rwa [show j+1+k=j+(k+1) by omega] at out
      · have inc := spreadStep (A:=center s) adj
        have d : 0<pathDebt (center s) W (j+1) := by unfold pathDebt;omega
        exact ⟨⟨j,k,w,b,W,checkQ s,hist,guard,travel,st,orig,by omega,Or.inr ⟨rfl,d⟩,all⟩⟩
    · subst W
      have ne : Q≠checkQ s := by rintro rfl; exact (sameQueenKing orig).1.1 rfl
      exact ⟨⟨j,k,w,b,w,Q,hist,guard,travel,st,orig,by omega,Or.inl ⟨rfl,ne⟩,all⟩⟩

theorem startToFee {s T : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4)
    (st : Start (2*s+9) (center s) (checkQ s) (tr s i 6))
    (win : Win (2*s+9) T (center s) (checkQ s) (tr s i 6)) :
    Nonempty (FeeCut s T (tr s i 6)) := by
  have result := pickFee (FreeLine.nil : FreeLine s (tr s i 6) 0 (center s) (tr s i 6))
    (.root lo hi) (by simp [spread]) st win
  simpa using result

abbrev FeeCut.J {s T B0} (c : FeeCut s T B0) := jStep c.j c.w c.W
abbrev FeeCut.Z {s T B0} (c : FeeCut s T B0) := zStep 0 c.w c.W

theorem adjBack {p q : P4} (h : KAdj p q) : KAdj q p := by
  simp [KAdj,abs_le,Prod.ext_iff] at h ⊢
  omega

theorem feeCount {s T : ℕ} {B0 : P4} (c : FeeCut s T B0) :
    c.J+c.Z+c.k=T ∧ spread (center s) c.W≤c.J ∧ charge s c.J c.Z c.W=2 ∧
      ((c.J=c.j ∧ c.Z=1 ∧ pathDebt (center s) c.W c.J=0) ∨
      (c.J=c.j+1 ∧ c.Z=0 ∧
        (pathDebt (center s) c.W c.J=1 ∨ pathDebt (center s) c.W c.J=2))) := by
  obtain ⟨len,trav,_⟩ := counterStep (z:=0) (show spread (center s) c.w≤c.j by rw [c.travel]) c.move
  have t := c.time
  change c.J+c.Z=(c.j+0)+1 at len
  refine ⟨by omega,trav,?_,?_⟩
  · rcases c.fee with ⟨eq,_⟩|⟨eq,pos⟩
    · simp [charge,jStep,zStep,eq,pathDebt,c.travel]
    · have adj := (sameQueenKing (eq ▸ c.move : WMove (2*s+9) c.w (checkQ s) c.b c.W (checkQ s))).1
      have h := Ne.symm adj.1
      simp [jStep,zStep,h,charge,pos]
  · rcases c.fee with ⟨eq,_⟩|⟨eq,pos⟩
    · exact Or.inl ⟨by simp [jStep,eq],by simp [zStep,eq],by simp [jStep,eq,pathDebt,c.travel]⟩
    · have adj := (sameQueenKing (eq ▸ c.move : WMove (2*s+9) c.w (checkQ s) c.b c.W (checkQ s))).1
      have h := Ne.symm adj.1
      have step := spreadStep (A:=center s) (adjBack adj)
      have bound := c.travel
      right
      refine ⟨by simp [jStep,h],by simp [zStep,h],?_⟩
      simp only [jStep,h,if_false]
      unfold pathDebt at pos ⊢
      omega

theorem legalFar {n : ℕ} {w q b W Q : P4} (p : Start n w q b) (m : WMove n w q b W Q) :
    Apart W b := by
  obtain ⟨_,_,_,_,ne,far,_⟩ := afterPlacement p m
  simp [Apart,KAdj,abs_le,Prod.ext_iff] at ne far ⊢
  omega

/-- Any reply from the very same true-depth source gives the first
    physical layer and original-coordinate file band, regardless of
    whether the continuation certificate promises a lower floor. -/
theorem feeReplyGeometry {s T : ℕ} {B0 f : P4} (c : FeeCut s T B0)
    (r : BMove (2*s+9) c.W c.Q c.b f) :
    Edge (2*s+9) ((s:ℤ)+1) f ∧ (s:ℤ)+1≤f.1 ∧ f.1≤(s:ℤ)+5 ∧
      c.b.1-1≤f.1 ∧ f.1≤c.b.1+1 := by
  obtain ⟨ed,cap⟩ := freeGuardDepth (n:=2*s+9) (by omega) c.guard
  have adj := r.2.1
  simp [Edge,KAdj,abs_le] at ed adj ⊢
  omega

/-- After first cost: either the oddReset keeper is already installed,
    or full depth is still present and the first two units are unspent. -/
def Paid6 (s k j z : ℕ) (w q b : P4) : Prop :=
  spread (center s) w≤j ∧
    (Paid s k j z w q b ∨ (Edge (2*s+9) ((s:ℤ)+2) b ∧ 2≤charge s j z w))

structure FeeReply {s T : ℕ} {B0 : P4} (c : FeeCut s T B0) where
  f : P4
  reply : BMove (2*s+9) c.W c.Q c.b f
  start : Start (2*s+9) c.W c.Q f
  tail : Win (2*s+9) c.k c.W c.Q f
  layer : Edge (2*s+9) ((s:ℤ)+1) f
  file : (s:ℤ)+1≤f.1 ∧ f.1≤(s:ℤ)+5
  paid : Paid6 s c.k c.J c.Z c.W c.Q f

def makeFeeReply {s T : ℕ} {B0 f : P4} (c : FeeCut s T B0)
    (r : BMove (2*s+9) c.W c.Q c.b f) (p : Paid6 s c.k c.J c.Z c.W c.Q f) : FeeReply c :=
  ⟨f,r,stepStart c.start c.move r (c.all f r).1,(c.all f r).2,
    (feeReplyGeometry c r).1,⟨(feeReplyGeometry c r).2.1,(feeReplyGeometry c r).2.2.1⟩,p⟩

/-- Covers both kinds of first fee, with no fixed edge or high regime.
    The historical proof is passed through its already checked interface. -/
theorem oddSplice {s T : ℕ} {B0 : P4} (reset : OddResetAt s) (c : FeeCut s T B0) :
    ∃ p : FeeReply c, Fixed (2*s+9) (s:ℤ) c.Q c.k c.W p.f := by
  obtain ⟨ed,_⟩ := freeGuardDepth (n:=2*s+9) (by omega) c.guard
  obtain ⟨_,_,_,ne,_⟩ := afterPlacement c.start c.move
  obtain ⟨f,r,take|p⟩ := reset c.k (m:=(s:ℤ)+2) (by omega) (by omega) ed ne (legalFar c.start c.move)
  · exact ((c.all f r).1 take).elim
  · have fixed : Fixed (2*s+9) (s:ℤ) c.Q c.k c.W f := by
      convert p using 1 <;> omega
    obtain ⟨_,trav,money,_⟩ := feeCount c
    have paid : Paid s c.k c.J c.Z c.W c.Q f :=
      ⟨s,by omega,by omega,by omega,Or.inr fixed⟩
    exact ⟨makeFeeReply c r ⟨trav,Or.inl paid⟩,fixed⟩

/-- Optional full-depth mount. At this floor physically R≤1. On the
    very same old high-band reply the two paid units remain available
    for one later reset, even if that next white turn is a king turn. -/
theorem highSplice {s T R : ℕ} {B0 : P4} (c : FeeCut s T B0)
    (F : Frame4 (2*s+9)) (pos : 0<R)
    (fit : OldMount (2*s+9) (s+2) R c.W c.b F) :
    ∃ p : FeeReply c, R=1 ∧ Edge (2*s+9) ((s:ℤ)+2) p.f ∧
      ∃ J Z, J+Z=1 ∧ Marked (2*s+9) (s+2) (F.toFun c.w) (F.toFun (checkQ s))
        (F.toFun c.b) J Z (F.toFun c.W) (F.toFun c.Q) (F.toFun p.f) := by
  have one : R=1 := by have lim := fullHasOneTurn fit.1; omega
  obtain ⟨f,r,take|⟨d,J,Z,len,marked⟩⟩ := mountOnExit F pos fit c.start c.move
  · exact ((c.all f r).1 take).elim
  · obtain ⟨_,trav,charge,_⟩ := feeCount c
    exact ⟨makeFeeReply c r ⟨trav,Or.inr ⟨d,by omega⟩⟩,one,d,J,Z,len,marked⟩

#print axioms startToFee
#print axioms feeCount
#print axioms feeReplyGeometry
#print axioms oddSplice
#print axioms highSplice
end OMA.S_oeis_a225551.SolLower6
