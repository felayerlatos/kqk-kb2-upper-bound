module
public import L6Splice
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower6
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

/-- Same corrected non-north first reply as lower5: [3,6] goes to
    [2,6], and [4,6] goes to [3,6]. The next king move is first fee. -/
theorem eastThenSouthFee (s : ℕ) {i : ℤ} (lo : 3≤i) (hi : i≤4) :
    let q := checkQ s
    let u := tr s 5 4
    let W := tr s 5 3
    let b0 := tr s i 6
    let b := tr s (i-1) 6
    FreeLine s b0 1 u b ∧ Start (2*s+9) u q b ∧ Edge (2*s+9) ((s:ℤ)+2) b ∧
    b=tr s (seatX i) 6 ∧ WMove (2*s+9) u q b W q ∧
    pathDebt (center s) W 2=1 ∧ ¬NoHigh W b := by
  dsimp only
  have st : Start (2*s+9) (center s) (checkQ s) (tr s i 6) :=
    ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked (by geo)⟩
  have m : WMove (2*s+9) (center s) (checkQ s) (tr s i 6) (tr s 5 4) (checkQ s) :=
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩
  have r : BMove (2*s+9) (tr s 5 4) (checkQ s) (tr s i 6) (tr s (i-1) 6) :=
    ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
  have nc : tr s (i-1) 6≠checkQ s := by geo
  have g : FreeGuard s 1 (tr s 5 4) (tr s (i-1) 6) :=
    .rank (by unfold RowSix; geo) (by simp [MissNorth,tr]) (by geo)
  have travel : spread (center s) (tr s 5 4)=1 := by rw [translatedSpread]; decide
  have same : tr s (i-1) 6=tr s (seatX i) 6 := by unfold seatX; split <;> geo
  refine ⟨.step .nil m r nc travel g,stepStart st m r nc,by geo,same,
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,?_⟩
  · rw [pathDebt,translatedSpread]
    decide
  · simp [NoHigh,spread,max_le_iff,abs_le,tr]

/-- Actual first King fee, high south and east, but neither axis
    has transverse room at full depth, even with either mirror. -/
theorem paidHighNotEnough (s R : ℕ) (pos : 0<R) :
    ¬∃ a flip, OldMount (2*s+9) (s+2) R (tr s 5 3) (tr s 2 6) (fullFrame (2*s+9) a flip) := by
  rintro ⟨a,flip,h⟩
  have lim := fullHasOneTurn h.1
  have r : R=1 := by omega
  subst R
  have t := (mountRoom (a:=a)).mp ⟨flip,h⟩
  cases a <;> simp [coreFrame,Frame4.chain,Frame4.identity,Frame4.transpose,
    Frame4.mirror,DeepArrival.FileMirror.rot,tr] at t <;> omega

/-- First queen fee from the centre need not be high in any direction. -/
theorem directQueenFee (s : ℕ) {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    WMove (2*s+9) (center s) (checkQ s) (tr s i 6) (center s) (tr s 6 4) ∧
    tr s 6 4≠checkQ s ∧ NoHigh (center s) (tr s i 6) := by
  refine ⟨Or.inr ⟨rfl,by geo,by geo,by geo,(0,-1),by decide,1,by decide,by geo,?_⟩,by geo,?_⟩
  · intro l l1 hi
    omega
  · exact le_of_eq (centerGap lo hi)

def southSeatFrame (s : ℕ) : Frame4 (2*s+9) := fullFrame (2*s+9) .south true

theorem goodPaidMount (s : ℕ) :
    OldMount (2*s+9) (s+2) 1 (tr s 5 3) (tr s 3 6) (southSeatFrame s) := by
  simp [OldMount,HighRoom,southSeatFrame,fullFrame,coreFrame,Frame4.chain,
    Frame4.transpose,Frame4.mirror,DeepArrival.FileMirror.rot,tr]
  omega

/-- The same fee, with one more transverse column available. There is
    an actual full-depth reply, with the file band and Marked witness
    on the very same square. No Win assumption is needed for this move. -/
theorem paidSouthLocal (s : ℕ) :
    let F := southSeatFrame s
    let q := checkQ s
    let w := tr s 5 4
    let W := tr s 5 3
    let b := tr s 3 6
    ∃ f, BMove (2*s+9) W q b f ∧ Edge (2*s+9) ((s:ℤ)+2) f ∧
      ((s:ℤ)+2≤f.1 ∧ f.1≤(s:ℤ)+4) ∧
      ∃ J Z, J+Z=1 ∧ Marked (2*s+9) (s+2) (F.toFun w) (F.toFun q) (F.toFun b)
        J Z (F.toFun W) (F.toFun q) (F.toFun f) := by
  dsimp only
  obtain ⟨_,st,_,_,m,_,_⟩ := eastThenSouthFee s (i:=4) (by decide) (by decide)
  obtain ⟨f,r,take|⟨g,J,Z,t,mk⟩⟩ := mountOnExit (southSeatFrame s) (by decide) (goodPaidMount s) st m
  · subst f
    have a := r.2.1
    simp [KAdj,tr,abs_le] at a
  · have a := r.2.1
    simp [KAdj,tr,abs_le] at a
    exact ⟨f,r,g,by omega,J,Z,t,mk⟩

#print axioms eastThenSouthFee
#print axioms paidHighNotEnough
#print axioms directQueenFee
#print axioms paidSouthLocal
end OMA.S_oeis_a225551.SolLower6
