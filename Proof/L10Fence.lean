module
public import L9Repay
public import L9Outer
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/- The two eight-square tile arguments below are ported from the
   project's geodesic-surplus/HalfPlane.lean. Here they are checked
   directly against the Sol handoff rules and the new depth ledger. -/
abbrev Pt := P4
def Free (q b : Pt) : Prop := ¬DefenseLine q b
private def sub (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
private def plus (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)

private theorem mkReply {n : ℕ} {w q b f : Pt} (on : OnBoard n f)
    (adj : KAdj b f) (apart : Apart w f) (safe : f=q ∨ Free q f) :
    BMove n w q b f := by
  have diff : f≠w := by
    intro e
    rw [e] at apart
    unfold Apart at apart
    omega
  have far : ¬KAdj f w := by
    intro h
    simp [KAdj,abs_le,Apart] at h apart
    omega
  exact ⟨on,adj,diff,far,safe.imp id centre_not_attacked⟩


private def strip0 (p : Pt) := -2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0
private def strip1 (p : Pt) := -1 ≤ p.1 ∧ p.1 ≤ 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0
private theorem tiles0 (q : Pt) (nz : q ≠ (0,0)) :
    (KAdj (0,0) q ∧ q.2 ≤ 0) ∨
    ∃ a f : Pt, strip0 a ∧ strip0 f ∧ KAdj (0,0) a ∧ KAdj a f ∧ Free q a ∧ Free q f := by
  by_cases c0 : q.1-q.2 = -1
  · by_cases c1 : q.1 = -1
    · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
    · by_cases c2 : q.1 = -2
      · right; refine ⟨(1,0),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
        simp [Free,DefenseLine,Prod.ext_iff] at *; omega
      · right; refine ⟨(-1,-1),(-2,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
        simp [Free,DefenseLine,Prod.ext_iff] at *; omega
  · by_cases c1 : q.1 = -1
    · by_cases c2 : q.2 = -1
      · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
      · by_cases c3 : q.1+q.2 = -3
        · right; refine ⟨(1,-1),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
          simp [Free,DefenseLine,Prod.ext_iff] at *; omega
        · by_cases c4 : q.1+q.2 = 1
          · right; refine ⟨(0,-1),(1,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
          · right; refine ⟨(0,-1),(1,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
    · by_cases c2 : q.2 = 0
      · by_cases c3 : q.1 = -2
        · right; refine ⟨(0,-1),(1,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
          simp [Free,DefenseLine,Prod.ext_iff] at *; omega
        · by_cases c4 : q.1 = 1
          · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
          · right; refine ⟨(-1,-1),(0,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
      · by_cases c3 : q.1+q.2 = -1
        · by_cases c4 : q.1 = -2
          · right; refine ⟨(1,0),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
          · by_cases c5 : q.2 = -1
            · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
            · right; refine ⟨(-1,-1),(-2,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
              simp [Free,DefenseLine,Prod.ext_iff] at *; omega
        · by_cases c4 : q.2 = -1
          · by_cases c5 : q.1 = 1
            · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
            · right; refine ⟨(-1,0),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
              simp [Free,DefenseLine,Prod.ext_iff] at *; omega
          · by_cases c5 : q.1 = -2
            · by_cases c6 : q.1+q.2 = 1
              · right; refine ⟨(-1,-1),(0,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,DefenseLine,Prod.ext_iff] at *; omega
              · by_cases c7 : q.1-q.2 = 1
                · right; refine ⟨(1,-1),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                  simp [Free,DefenseLine,Prod.ext_iff] at *; omega
                · right; refine ⟨(0,-1),(1,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                  simp [Free,DefenseLine,Prod.ext_iff] at *; omega
            · by_cases c6 : q.1+q.2 = -3
              · right; refine ⟨(-1,-1),(-2,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,DefenseLine,Prod.ext_iff] at *; omega
              · right; refine ⟨(-1,0),(-2,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,DefenseLine,Prod.ext_iff] at *; omega

private theorem tiles1 (q : Pt) (nz : q ≠ (0,0)) :
    (KAdj (0,0) q ∧ q.2 ≤ 0) ∨
    ∃ a f : Pt, strip1 a ∧ strip1 f ∧ KAdj (0,0) a ∧ KAdj a f ∧ Free q a ∧ Free q f := by
  by_cases c0 : q.1+q.2 = 1
  · by_cases c1 : q.1 = 1
    · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
    · by_cases c2 : q.1 = 2
      · right; refine ⟨(-1,0),(0,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
        simp [Free,DefenseLine,Prod.ext_iff] at *; omega
      · right; refine ⟨(1,-1),(2,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
        simp [Free,DefenseLine,Prod.ext_iff] at *; omega
  · by_cases c1 : q.1 = 1
    · by_cases c2 : q.2 = -1
      · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
      · by_cases c3 : q.1-q.2 = 3
        · right; refine ⟨(-1,-1),(0,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
          simp [Free,DefenseLine,Prod.ext_iff] at *; omega
        · by_cases c4 : q.1-q.2 = -1
          · right; refine ⟨(0,-1),(-1,-1),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
          · right; refine ⟨(0,-1),(-1,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
    · by_cases c2 : q.2 = 0
      · by_cases c3 : q.1 = 2
        · right; refine ⟨(0,-1),(-1,-1),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
          simp [Free,DefenseLine,Prod.ext_iff] at *; omega
        · by_cases c4 : q.1 = -1
          · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
          · right; refine ⟨(1,-1),(0,-1),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
      · by_cases c3 : q.1-q.2 = 1
        · by_cases c4 : q.1 = 2
          · right; refine ⟨(-1,0),(0,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,DefenseLine,Prod.ext_iff] at *; omega
          · by_cases c5 : q.2 = -1
            · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
            · right; refine ⟨(1,-1),(2,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
              simp [Free,DefenseLine,Prod.ext_iff] at *; omega
        · by_cases c4 : q.2 = -1
          · by_cases c5 : q.1 = -1
            · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
            · right; refine ⟨(1,0),(0,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
              simp [Free,DefenseLine,Prod.ext_iff] at *; omega
          · by_cases c5 : q.1 = 2
            · by_cases c6 : q.1+q.2 = -1
              · right; refine ⟨(-1,-1),(0,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,DefenseLine,Prod.ext_iff] at *; omega
              · by_cases c7 : q.1-q.2 = -1
                · right; refine ⟨(1,-1),(0,-1),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                  simp [Free,DefenseLine,Prod.ext_iff] at *; omega
                · right; refine ⟨(0,-1),(-1,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                  simp [Free,DefenseLine,Prod.ext_iff] at *; omega
            · by_cases c6 : q.1-q.2 = 3
              · right; refine ⟨(1,-1),(2,0),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,DefenseLine,Prod.ext_iff] at *; omega
              · right; refine ⟨(1,0),(2,-1),by unfold strip1; decide,by unfold strip1; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,DefenseLine,Prod.ext_iff] at *; omega

/-- The current black square and an alternating partner, both on the rear side. -/
def Pair (n : ℕ) (m H : ℤ) (q b : Pt) := ∃ f : Pt,
    Edge n m b ∧ b.2 ≤ H ∧ Free q b ∧ KAdj b f ∧ Edge n m f ∧ f.2 ≤ H ∧ Free q f

theorem walk {n : ℕ} {m H : ℤ} {u q b : Pt} (hm : 0 ≤ m) (sep : H+2 ≤ u.2)
    (h : Pair n m H q b) : ∃ f, BMove n u q b f ∧ Pair n m H q f := by
  obtain ⟨f,eb,hb,fb,adj,ef,hf,ff⟩:=h
  refine ⟨f,mkReply ?_ adj ?_ (Or.inr ff),b,ef,hf,ff,?_,eb,hb,fb⟩
  · simp [Edge,OnBoard] at *; omega
  · simp [Apart]; omega
  · simp [KAdj,abs_le,Prod.ext_iff] at *; omega

theorem reset {n : ℕ} {m H : ℤ} {w q b : Pt}
    (hm : 1 ≤ m) (room : 2*m+2 ≤ (n:ℤ)) (eb : Edge n m b)
    (hb : b.2 ≤ H) (sep : H+2 ≤ w.2) (qb : q≠b) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Pair n (m-1) H q f) := by
  let v := sub q b
  have nz : v≠(0,0) := by simp [v,sub,Prod.ext_iff] at *;omega
  have applyTiles (S : Pt → Prop)
      (fit : ∀ z, S z → Edge n (m-1) (plus b z) ∧ (plus b z).2 ≤ H)
      (tiles : (KAdj (0,0) v ∧ v.2 ≤ 0) ∨
        ∃ a f : Pt, S a ∧ S f ∧ KAdj (0,0) a ∧ KAdj a f ∧ Free v a ∧ Free v f) :
      ∃ f, BMove n w q b f ∧ (f=q ∨ Pair n (m-1) H q f) := by
    rcases tiles with ⟨adj,low⟩|⟨a,f,ha,hf,adj,af,fa,ff⟩
    · refine ⟨q,mkReply ?_ ?_ ?_ (Or.inl rfl),Or.inl rfl⟩
      · simp [KAdj,Edge,OnBoard,v,sub,abs_le] at *;omega
      · simp [KAdj,sub,v,Prod.ext_iff,abs_le] at *;omega
      · simp [Apart,sub,v] at *;omega
    · obtain ⟨ea,la⟩:=fit a ha
      obtain ⟨ef,lf⟩:=fit f hf
      have sa : Free q (plus b a) := by simp [Free,DefenseLine,plus,sub,v] at *;omega
      have sf : Free q (plus b f) := by simp [Free,DefenseLine,plus,sub,v] at *;omega
      refine ⟨plus b a,mkReply ?_ ?_ ?_ (Or.inr sa),Or.inr ⟨plus b f,ea,la,sa,?_,ef,lf,sf⟩⟩
      · simp [OnBoard,Edge] at *;omega
      · simp [KAdj,plus,abs_le,Prod.ext_iff] at *;omega
      · simp [Apart] at *;omega
      · simp [KAdj,plus,abs_le,Prod.ext_iff] at *;omega
  by_cases hi : m+1 ≤ b.1
  · apply applyTiles strip0 _ (tiles0 v nz)
    intro z hz;simp [strip0,Edge,plus] at *;omega
  · apply applyTiles strip1 _ (tiles1 v nz)
    intro z hz;simp [strip1,Edge,plus] at *;omega


theorem pairDepth {n : ℕ} {m H : ℤ} {q b : Pt} (p : Pair n m H q b) : Edge n m b :=
  p.choose_spec.1

structure Fence (s : ℕ) (F : Frame4 (2*s+9)) (H C m : ℤ) (j z : ℕ) (w q b : Pt) : Prop where
  floor : 0≤m
  room : 2*m+2≤(2*s+9:ℕ)
  pair : Pair (2*s+9) m H (F.toFun q) (F.toFun b)
  sep : H+2≤(F.toFun w).2
  budget : (s:ℤ)+2-m-z-pathDebt (center s) w j≤C

theorem fenceDebt {s j z : ℕ} {F : Frame4 (2*s+9)} {H C m : ℤ} {w q b : Pt}
    (p : Fence s F H C m j z w q b) : unpaid s j z w b≤C := by
  have ed := F.depth (pairDepth p.pair)
  rw [F.left] at ed
  have g := edgeIffDepth.mp ed
  have a := p.budget
  unfold unpaid
  omega

/-- Same-branch step, for arbitrary legal white relocations while
    the gate remains open. A replacement queen is charged just once. -/
theorem fenceStep {s j z : ℕ} {F : Frame4 (2*s+9)} {H C m : ℤ} {w q b W Q : Pt}
    (p : Fence s F H C m j z w q b) (pos : 0<m)
    (st : Start (2*s+9) w q b) (mv : WMove (2*s+9) w q b W Q)
    (within : H+2≤(F.toFun W).2) :
    ∃ f, BMove (2*s+9) W Q b f ∧ (f=Q ∨
      Fence s F H C (if W=w then m-1 else m) (jStep j w W) (zStep z w W) W Q f) := by
  have orig := mv
  rcases mv with ⟨eq,_,adj,_⟩|⟨eq,_⟩
  · subst Q
    have neq := Ne.symm adj.1
    obtain ⟨f,v,a⟩ := walk p.floor within p.pair
    refine ⟨F.back f,F.reply v,Or.inr ?_⟩
    simp only [neq,if_false,jStep,zStep]
    have bound := spreadStep (A:=center s) adj
    have credit := p.budget
    exact ⟨p.floor,p.room,by simpa only [F.right] using a,within,by unfold pathDebt at *;omega⟩
  · subst W
    obtain ⟨_,_,_,ne,_⟩ := afterPlacement st orig
    have neq : F.toFun Q≠F.toFun b := by
      intro e
      exact ne (by simpa only [F.left] using congrArg F.back e)
    have row := p.pair.choose_spec.2.1
    obtain ⟨f,v,tc|a⟩ := reset (by omega) p.room (pairDepth p.pair) row within neq
    · exact ⟨F.back f,F.reply v,Or.inl (by rw [tc,F.left])⟩
    · refine ⟨F.back f,F.reply v,Or.inr ?_⟩
      simp only [if_true,jStep,zStep]
      have num := p.room
      have credit := p.budget
      exact ⟨by omega,by omega,by simpa only [F.right] using a,within,by omega⟩

/-- No actual future branch can overspend a reserve already brought
    to zero: its true depth and additional expenditure are nonnegative. -/
theorem settled {s j z j' z' : ℕ} {F : Frame4 (2*s+9)} {H C : ℤ} {w q b W B : Pt}
    (p : Fence s F H C 0 j z w q b) (on : OnBoard (2*s+9) B)
    (zmono : z≤z') (pmono : pathDebt (center s) w j≤pathDebt (center s) W j') :
    unpaid s j' z' W B≤C := by
  have ed : Edge (2*s+9) (0:ℤ) B := by
    simpa [Edge,OnBoard] using on
  have g := edgeIffDepth.mp ed
  have credit := p.budget
  unfold unpaid
  omega

#print axioms reset
#print axioms fenceStep
#print axioms settled
end OMA.S_oeis_a225551.SolLower10
