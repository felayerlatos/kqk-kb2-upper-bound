module
public import L10Fence
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev W0 (s : ℕ) := place s (3,6)
abbrev Q0 (s : ℕ) := place s (4,5)
abbrev B0 (s : ℕ) := place s (1,7)
abbrev WN (s : ℕ) := place s (2,5)
abbrev BN (s : ℕ) := place s (2,8)
abbrev BN' (s : ℕ) := place s (3,8)
abbrev BE (s : ℕ) := place s (3,7)

abbrev N (s : ℕ) := 2*s+9
def west (s : ℕ) : Frame4 (N s) := Frame4.transpose (N s)
def north (s : ℕ) : Frame4 (N s) := coreFrame (N s) .south
def east (s : ℕ) : Frame4 (N s) := (Frame4.mirror (N s)).chain (Frame4.transpose (N s))

local macro "geo" : tactic =>
  `(tactic| (simp [west,north,east,Frame4.transpose,Frame4.mirror,Frame4.chain,coreFrame,
    DeepArrival.FileMirror.rot,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

private theorem localWhite {s : ℕ} {w q b W Q : Pt}
    (ok : StraightTurn.whiteOK winBox w q b W Q=true) :
    WMove (N s) (place s w) (place s q) (place s b) (place s W) (place s Q) :=
  whiteRel ok

private theorem localBlack {s : ℕ} {w q b f : Pt}
    (on : StraightTurn.inside winBox f=true)
    (mem : f∈localReplies w q b) :
    BMove (N s) (place s w) (place s q) (place s b) (place s f) := by
  change BMove (N s) (tile (s,s) w) (tile (s,s) q) (tile (s,s) b) (tile (s,s) f)
  apply tileBlack.mpr
  refine ⟨?_,mem⟩
  change decide (0≤f.1 ∧ f.1≤8 ∧ 0≤f.2 ∧ f.2≤8)=true at on
  have box := of_decide_eq_true on
  simp only [N,OnBoard,tile,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

/-- Same actual three replies from i=4, including the early repayment. -/
theorem bankActual (s : ℕ) :
    PaidLine s 0 0 (center s) (checkQ s) (tr s 4 6) 3 2 1 (W0 s) (Q0 s) (B0 s) := by
  let A : Pt := (4,4)
  let C : Pt := (6,5)
  let D : Pt := (4,6)
  let P : Pt := (4,5)
  let F : Pt := (3,7)
  let U : Pt := (3,5)
  let G : Pt := (2,8)
  let V : Pt := (3,6)
  let B : Pt := (1,7)
  have m1 := localWhite (s:=s) (w:=A) (q:=C) (b:=D) (W:=A) (Q:=P) (by decide)
  have n1 := localBlack (s:=s) (w:=A) (q:=P) (b:=D) (f:=F) (by decide) (by decide)
  have m2 := localWhite (s:=s) (w:=A) (q:=P) (b:=F) (W:=U) (Q:=P) (by decide)
  have n2 := localBlack (s:=s) (w:=U) (q:=P) (b:=F) (f:=G) (by decide) (by decide)
  have m3 := localWhite (s:=s) (w:=U) (q:=P) (b:=G) (W:=V) (Q:=P) (by decide)
  have n3 := localBlack (s:=s) (w:=V) (q:=P) (b:=G) (f:=B) (by decide) (by decide)
  have p1 := PaidLine.step (PaidLine.nil (s:=s) (J:=0) (Z:=0)
      (A:=place s A) (Q0:=place s C) (O:=place s D)) m1 n1 (fun e => (by decide : F≠P) (placeEq.mp e))
  have p2 := PaidLine.step p1 m2 n2 (fun e => (by decide : G≠P) (placeEq.mp e))
  have p3 := PaidLine.step p2 m3 n3 (fun e => (by decide : B≠P) (placeEq.mp e))
  simpa [A,C,D,P,F,U,G,V,B,jStep,zStep,placeEq] using p3

/-- Among the actual replies at this early cut, only [1,7] pays the
    entire loan. Squares from a nominal larger board are not admitted
    if outside the physical board. -/
theorem repaymentUnique {s : ℕ} {f : Pt}
    (r : BMove (N s) (W0 s) (Q0 s) (BN s) f) (g : Edge (N s) ((s:ℤ)+1) f) :
    f=B0 s := by
  change BMove (N s) (tile (s,s) (3,6)) (tile (s,s) (4,5)) (tile (s,s) (2,8)) f at r
  obtain ⟨u,mem,rfl,_⟩ := realTileReplies.mp r
  have listed : (localReplies (3,6) (4,5) (2,8)).all
      (fun p => decide (p=(1,7) ∨ 8≤p.2))=true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at listed
  rcases listed u mem with rfl|high
  · rfl
  · simp [Edge,N,tile] at g
    omega

theorem westEntry (s : ℕ) : Fence s (west s) ((s:ℤ)+1) 0 ((s:ℤ)+1) 2 1 (W0 s) (Q0 s) (B0 s) := by
  refine ⟨by omega,by omega,⟨(west s).toFun (place s (1,6)),?_⟩,by geo,?_⟩
  · geo
  · rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide]
    omega

theorem debtBankZero (s : ℕ) : unpaid s 2 1 (W0 s) (B0 s)=0 := by
  have e := translatedDepth s (1,7)
  unfold unpaid
  rw [e,shiftedDebt]
  have a : trueDepth 9 (1,7)=1 := by decide
  have b : pathDebt (4,4) (3,6) 2=0 := by decide
  omega

/-- The immediate west exit cannot go north for free. It is exactly
    [2,5], and the mirror frame mounts a northern reserve of depth s. -/
theorem firstWestExit {s : ℕ} {U : Pt}
    (m : WMove (N s) (W0 s) (Q0 s) (B0 s) U (Q0 s))
    (out : ((west s).toFun U).2<((s:ℤ)+1)+2) :
    U=WN s ∧
      BMove (N s) U (Q0 s) (B0 s) (BN s) ∧
      Fence s (north s) (s:ℤ) 0 (s:ℤ) 3 1 U (Q0 s) (BN s) := by
  have mm := sameQueenKing m
  have pos : U=WN s := by
    simp [west,Frame4.transpose] at out
    simp [tr,KAdj,abs_le,Prod.ext_iff] at mm ⊢
    omega
  subst U
  refine ⟨rfl,?_,⟨by omega,by omega,⟨(north s).toFun (BN' s),?_⟩,by geo,?_⟩⟩
  · exact replyOffRay (by geo) (by geo) (by geo) (by geo)
  · geo
  · rw [shiftedDebt,show pathDebt (4,4) (2,5) 3=1 by decide]
    omega

/-- Any first king advance since the flip to north is still inside the
    fence. The depth-s seat chosen here is the same one used later. -/
theorem northFirstSwap {s : ℕ} {U : Pt}
    (m : WMove (N s) (WN s) (Q0 s) (BN s) U (Q0 s)) :
    U.2≤(s:ℤ)+6 ∧ BMove (N s) U (Q0 s) (BN s) (BN' s) := by
  have step := (sameQueenKing m).1
  have hi : U.2≤(s:ℤ)+6 := by
    simp [tr,KAdj,abs_le] at step
    omega
  refine ⟨hi,replyOffRay (by geo) (by geo) ?_ (by geo)⟩
  simp [Apart,tr]
  omega

/-- At the first possible north-gate breach in a king-only continuation,
    the real upper seat forces the king into one of two files. Black
    turns east, with a real full-layer gain against the old reserve. -/
theorem earliestNorthToEast {s : ℕ} {U V : Pt}
    (m : WMove (N s) (WN s) (Q0 s) (BN s) U (Q0 s))
    (next : WMove (N s) U (Q0 s) (BN' s) V (Q0 s)) (out : (s:ℤ)+6<V.2) :
    (V=place s (0,7) ∨ V=place s (1,7)) ∧
      BMove (N s) V (Q0 s) (BN' s) (BE s) ∧
      Edge (N s) ((s:ℤ)+1) (BE s) ∧
      Fence s (east s) ((s:ℤ)+5) 0 (s:ℤ) 5 1 V (Q0 s) (BE s) := by
  have m1 := (sameQueenKing m).1
  have m2 := sameQueenKing next
  have loc : V=place s (0,7) ∨ V=place s (1,7) := by
    simp [tr,KAdj,abs_le,Prod.ext_iff] at m1 m2 ⊢
    omega
  refine ⟨loc,?_,by geo,?_⟩
  · rcases loc with rfl|rfl <;> exact replyOffRay (by geo) (by geo) (by geo) (by geo)
  · refine ⟨by omega,by omega,⟨(east s).toFun (BN' s),?_⟩,?_,?_⟩
    · geo
    · rcases loc with rfl|rfl <;> geo
    · rcases loc with rfl|rfl <;> rw [shiftedDebt] <;>
        simp only [show pathDebt (4,4) (0,7) 5=1 by decide,
          show pathDebt (4,4) (1,7) 5=2 by decide] <;> omega

#print axioms bankActual
#print axioms repaymentUnique
#print axioms westEntry
#print axioms debtBankZero
#print axioms firstWestExit
#print axioms northFirstSwap
#print axioms earliestNorthToEast
end OMA.S_oeis_a225551.SolLower10
