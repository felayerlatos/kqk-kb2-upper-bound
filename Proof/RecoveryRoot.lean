import RecoverySeam

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper97 SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112
open NearWestTrial NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 26000000

/-- Uniform deep entrance theorem, independent of finite whole-board tables. -/
theorem allDeepBoard75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (wo : OnBoard (board98 t) (i,(t:ℤ)-1)) (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (sw : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y)
    (deep : 8≤(t:ℤ)-2-y) (X : 1≤x) (Y : 1≤y) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have board : ((board98 t):ℤ)=2*s+3 := by simp [board98,s];omega
  have bigS : 36≤s := by dsimp [s];omega
  have H : 8≤s-y := deep
  have wEq : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have kEq : (2*s).toNat=2*t-4 := by dsimp [s];omega
  have qEq : (s+3,s)=((t:ℤ)+1,(t:ℤ)-2) := by simp [s,Prod.ext_iff];omega
  have X1 : x≤s+2 := by have z:=sw.2.1;dsimp [s];omega
  by_cases seam : x=s+2
  · have iEq : i=s+1 := by simp only [abs_le] at lag;omega
    by_cases edge : y=1
    · rw [←wEq,←qEq,←kEq,iEq,seam,edge]
      exact lastSeamAtOne board bigS
    · by_cases high : 17≤y
      · exact fastSeamBoardWith actualDeepDock big
          ⟨by dsimp [s] at seam;omega,high,deep⟩ lag cap
      · rw [←wEq,←qEq,←kEq]
        exact normalOrLowSeam board bigS X X1 Y H lag (by rwa [wEq]) (by omega)
  · rw [←wEq,←qEq,←kEq]
    exact normalOrLowSeam board bigS X X1 Y H lag (by rwa [wEq]) (by omega)

/-- A single skip captures all unresolved rows of the old second left reply. -/
def wholeLeftSkip (t : ℕ) (_ x y : ℤ) : Prop :=
  y=(t:ℤ)-7 ∨ y=(t:ℤ)-8 ∨ y=(t:ℤ)-9 ∨
    (8≤(t:ℤ)-2-y ∧ 1≤x ∧ 1≤y)

theorem fullLeftFirstReply75 {t : ℕ} (big : 38≤t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (wholeLeftSkip t) ?_ ?_
  · intro i x y on lag sw cap H
    rcases H with eq|eq|eq|⟨deep,X,Y⟩
    · subst y
      exact fifthWholeBoard98 (by omega) on lag cap sw
    · subst y
      exact sixthWholeBoard75 big on lag cap sw
    · subst y
      exact seventhWholeBoard75 big on lag cap sw
    · exact allDeepBoard75 big on lag cap sw deep X Y
  · intro i x y on lag sw cap old Y low miss
    exfalso
    have xp := sw.1.1
    have nonzero : x≠0 := fun a=>old (Or.inr (Or.inl a))
    apply miss
    unfold wholeLeftSkip
    omega

theorem firstTwoReplies75 {t : ℕ} (big : 38≤t) :
    let n := board98 t
    let B := ((t:ℤ),(t:ℤ))
    (BMove n (1,1) (1,0) B (at98 t (-1,-1)) ∧
      Win n (3*t-5) (1,1) (1,0) (at98 t (-1,-1))) ∧
    (BMove n (1,1) (1,0) B (at98 t (-1,0)) ∧
      Win n (3*t-5) (1,1) (1,0) (at98 t (-1,0))) := by
  dsimp only
  refine ⟨⟨?_,kb2Southwest98 (by omega)⟩,⟨?_,fullLeftFirstReply75 big⟩⟩
  · refine (rootFirstBlack97 (by omega) (by simp [board98];omega)).mpr ?_
    have E : ((at98 t (-1,-1)).1-(t:ℤ),(at98 t (-1,-1)).2-(t:ℤ))=((-1,-1):P45) := by
      simp [at98,add45,Prod.ext_iff]
    rw [E];decide
  · refine (rootFirstBlack97 (by omega) (by simp [board98];omega)).mpr ?_
    have E : ((at98 t (-1,0)).1-(t:ℤ),(at98 t (-1,0)).2-(t:ℤ))=((-1,0):P45) := by
      simp [at98,add45,Prod.ext_iff]
    rw [E];decide

#print axioms fullLeftFirstReply75
#print axioms firstTwoReplies75
end OMA.S_oeis_a225551.NearWestRecovery
