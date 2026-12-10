import ModerateWide

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 24000000

/-- Contrast with the wrong one-rank drop when the queen's file is
only one file to the east: Black simply captures it. -/
theorem seamOneRankCapture {n : ℕ} {s y : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (ym : 1≤y) (dy : y≤s-2) :
    BMove n (s+1,s+1) (s+3,y-1) (s+2,y) (s+3,y-1) := by
  refine ⟨?_,?_,?_,?_,Or.inl rfl⟩
  · simp [OnBoard];omega
  · simp [KAdj,Prod.ext_iff,abs_le]
  · simp [Prod.ext_iff] <;> omega
  · simp [KAdj,abs_le] <;> omega

/-- On the genuine one-file seam, drop two ranks below Black instead
of one. The first reply can no longer capture or cross to the east.
The leading clock is unchanged: the effective floor is one rank
farther down, exactly offsetting the one extra rank of allowed drift. -/
theorem moderateSeamCut {n : ℕ} {s y : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (ym : 12≤y)
    (depth : 23≤s-y) :
    Win n (2*s).toNat (s+1,s+1) (s+3,s) (s+2,y) := by
  let K := (2*s-2).toNat
  let w : P := (s+1,s+1)
  let q1 : P := (s+3,y-2)
  let b : P := (s+2,y)
  have WC : w.2=s+1 := rfl
  have WO : OnBoard n w := by simp [w,OnBoard];omega
  have BO : OnBoard n b := by simp [b,OnBoard];omega
  have Q1 : OnBoard n q1 := by simp [q1,OnBoard];omega
  have L1 : b.1<q1.1 := by dsimp [b,q1];omega
  have Y1 : q1.2<b.2 := by dsimp [b,q1];omega
  have S1 : b.2+3≤w.2 := by dsimp [b,w];omega
  have nc1 : ¬KAdj b q1 := by simp [KAdj,abs_le,b,q1]
  have first : WMove n w (s+3,s) b w q1 := by
    right
    refine ⟨rfl,Q1,?_,?_,(0,-1),by decide,(s-(y-2)).toNat,by omega,?_,?_⟩
    · simp [q1,w,Prod.ext_iff] <;> omega
    · simp [q1,b,Prod.ext_iff] <;> omega
    · simp [q1,Prod.ext_iff] <;> omega
    · intro k lo hi
      simp [w,b,Prod.ext_iff] <;> omega
  have activ1 := stripLiveNW (w:=w) BO Q1 L1 Y1 (by dsimp [b];omega) S1
  have reduce {v f : P} (vo : OnBoard n v) (fo : OnBoard n f)
      (str : stripNW v f) (VY : v.2=y-2) (VX : v.1≤s+5)
      (FX : s≤f.1 ∧ f.1≤s+3) (FY : f.2≤y+2) :
      Win n K w v f := by
    refine moderateMarchWith (extra:=1) (y:=y-1) (x0:=s+2) board size (by omega)
      (by omega) (by omega) (by omega) vo (by omega) (by omega) K WO fo str ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [w,abs_le];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [K,w];omega
  have clk : (2*s).toNat=K+1+1 := by dsimp [K];omega
  rw [clk]
  change Win n (K+1+1) w (s+3,s) b
  refine ⟨w,q1,first,Or.inr activ1,?_⟩
  intro p pm
  obtain ⟨np,qs⟩ := stripBlackNW L1 Y1 (by omega) nc1 pm
  refine ⟨np,?_⟩
  have pad := pm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at pad
  have sb := qs
  simp only [stripNW,q1,Prod.fst,Prod.snd] at sb
  by_cases west : p.1=s+1
  · exact liftBudget
      (reduce Q1 pm.1 qs rfl (by dsimp [q1];omega) ⟨by omega,by omega⟩ (by omega))
      (by omega)
  have PX : p.1=s+2 := by omega
  let v : P := (s+4,y-2)
  have vb : OnBoard n v := by simp [v,OnBoard];omega
  have second : WMove n w q1 p w v := by
    right
    refine ⟨rfl,vb,?_,?_,(1,0),by decide,1,by decide,?_,?_⟩
    · simp [v,w,Prod.ext_iff] <;> omega
    · simp [v,Prod.ext_iff];omega
    · simp [q1,v,Prod.ext_iff] <;> omega
    · intro k lo hi;omega
  have VL : p.1<v.1 := by dsimp [v];omega
  have VY : v.2<p.2 := by dsimp [v];omega
  have nC : ¬KAdj p v := by simp [v,KAdj,abs_le,PX]
  have live := stripLiveNW (w:=w) pm.1 vb VL VY (by omega) (by omega)
  refine ⟨w,v,second,Or.inr live,?_⟩
  intro f fm
  obtain ⟨no,str⟩ := stripBlackNW VL VY (by omega) nC fm
  have Fb := fm.2.1
  simp only [KAdj,abs_le] at Fb
  exact ⟨no,reduce vb fm.1 str rfl (by dsimp [v];omega) ⟨by omega,by omega⟩ (by omega)⟩

def middleAndSeamSkip (t : ℕ) (i x y : ℤ) : Prop :=
  moderateWideSkip t i x y ∨ (x=(t:ℤ) ∧ 12≤y ∧ 23≤(t:ℤ)-2-y)

theorem middleAndSeamBoard {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (use : middleAndSeamSkip t i x y) (wo : OnBoard (board98 t) (i,(t:ℤ)-1))
    (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  rcases use with wide|⟨seam,lo,deep⟩
  · exact moderateWideBoard big wide wo lag
  · have I : i=(t:ℤ)-1 := by simp only [abs_le] at lag;omega
    let s : ℤ := (t:ℤ)-2
    have r := moderateSeamCut (n:=board98 t) (s:=s)
      (by simp [s,board98];omega) (by dsimp [s];omega) lo deep
    convert r using 1 <;> simp [s,Prod.ext_iff] <;> omega

theorem leftWithMiddleAndSeam {t : ℕ} (big : 38≤t)
    (R : leftRemainderSkipNW t (fun i x y=>jointSkipNW t i x y ∨ middleAndSeamSkip t i x y)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (fun i x y=>jointSkipNW t i x y ∨ middleAndSeamSkip t i x y) ?_ R
  intro i x y on near sw cap incl
  rcases incl with (eq|deep)|md
  · change y=(t:ℤ)-7 at eq
    subst y
    exact fifthWholeBoard98 (by omega) on near cap sw
  · exact allDepthBoardNW big deep on near
  · exact middleAndSeamBoard big md on near cap

#print axioms seamOneRankCapture
#print axioms moderateSeamCut
#print axioms leftWithMiddleAndSeam
end OMA.S_oeis_a225551.NearWestTrial
