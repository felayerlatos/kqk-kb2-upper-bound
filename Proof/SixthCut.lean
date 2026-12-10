import FifthRoot

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper97 SolUpper98 SolUpper109 FourthRecovery FifthRecovery
open EdgeBridge (After)
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem wide1 {t : ℕ} (A : 38≤t) {b : P45} (B : northSector 2 b.swap) :
    Goal109 t ⟨1,7,(0,2),b⟩ :=
  northWideSwapGoal75 (p:=2) A (by decide) (by decide) B (by decide)

private theorem wide2 {t : ℕ} (A : 38≤t) {b : P45} (B : northSector 2 b.swap) :
    Goal109 t ⟨2,8,(0,2),b⟩ :=
  northWideSwapGoal75 (p:=2) A (by decide) (by decide) B (by decide)

/-- The exact two good siblings of the last mount. Same horizontal
queen slide, followed by a physical axis swap in the terminal theorems. -/
theorem lastGoodCentre75 {t : ℕ} (big : 38≤t) : Goal109 t ⟨1,6,(3,2),(0,0)⟩ :=
  oneStep109 (by omega) (u:=some (0,2)) (F:=[(1,0),(-1,0),(1,-1),(-1,-1)]) (by decide)
    ⟨wide1 big (by decide), swapGoal (earlyCheckSouthB109 (by omega)),
      wide1 big (by decide), swapGoal (earlyCheckSouthA109 (by omega)), True.intro⟩

theorem lastGoodRight75 {t : ℕ} (big : 38≤t) : Goal109 t ⟨1,6,(3,2),(2,0)⟩ :=
  oneStep109 (by omega) (u:=some (0,2)) (F:=[(3,0),(1,0),(2,1),(2,-1),(3,1),(1,-1)]) (by decide)
    ⟨wide1 big (by decide),wide1 big (by decide),wide1 big (by decide),wide1 big (by decide),
      wide1 big (by decide),wide1 big (by decide),True.intro⟩

theorem lastKingCentre75 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,7,(3,2),(0,0)⟩ :=
  oneStep109 (by omega) (u:=some (0,2)) (F:=[(1,0),(-1,0),(1,-1),(-1,-1)]) (by decide)
    ⟨wide2 big (by decide),swapGoal (routeNode109_501 (by omega)),
      wide2 big (by decide),swapGoal (routeNode109_498 (by omega)),True.intro⟩

theorem lastKingWest75 {t : ℕ} (big : 38≤t) : Goal109 t ⟨2,7,(3,2),(-1,0)⟩ :=
  oneStep109 (by omega) (u:=some (0,2)) (F:=[(-1,-1),(-2,1),(-2,-1)]) (by decide)
    ⟨swapGoal (routeNode109_498 (by omega)),swapGoal (routeNode109_504 (by omega)),
      swapGoal (routeNode109_497 (by omega)),True.intro⟩

/-- The common side slide cannot be used at the tight third child. -/
theorem captureAtLastTight75 {t : ℕ} (big : 38≤t) :
    BMove (board98 t) (1,1) (at98 t (0,2)) (at98 t (0,1)) (at98 t (0,2)) :=
  (menu109 (by omega) (by decide) (by decide) (by decide)).2 (by decide)

theorem sameSideSlideTooLoose75 {t k : ℕ} (big : 38≤t) :
    ¬ After (board98 t) k (1,1) (at98 t (0,2)) (at98 t (0,1)) := by
  intro h
  exact (h.2 _ (captureAtLastTight75 big)).1 rfl

def lastCentreSeat75 (t : ℕ) : Prop := Goal109 t ⟨1,6,(3,2),(0,1)⟩

def lastRoofPair75 (t : ℕ) : Prop :=
  Goal109 t ⟨2,7,(3,2),(1,1)⟩ ∧ Goal109 t ⟨2,7,(3,2),(-1,1)⟩

theorem lastSeatIfRoofPair75 {t : ℕ} (big : 38≤t) (pair : lastRoofPair75 t) :
    lastCentreSeat75 t :=
  oneStep109 (by omega) (u:=none) (F:=[(1,1),(-1,1),(0,0),(-1,0)]) (by decide)
    ⟨pair.1,pair.2,lastKingCentre75 big,lastKingWest75 big,True.intro⟩

private theorem mountLast75 {t : ℕ} (big : 38≤t) :
    WMove (board98 t) (1,1) (1,0) (at98 t (1,1)) (1,1) (at98 t (3,2)) := by
  right
  refine ⟨rfl,?_,?_,?_,(1,1),by decide,t+2,by omega,?_,?_⟩
  · simp [board98,at98,add45,OnBoard];omega
  · simp [at98,add45,Prod.ext_iff];omega
  · simp [at98,add45,Prod.ext_iff]
  · simp [at98,add45] <;> omega
  · intro j lo hi block
    simp [at98,add45,Prod.ext_iff] at block
    omega

theorem lastReplyIfSeat75 {t : ℕ} (big : 38≤t) (last : lastCentreSeat75 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,1)) := by
  rw [show 3*t-5=(3*t-6)+1 by omega]
  refine ⟨_,_,mountLast75 big,after109 (s:=1) (by omega) (by decide)
    (by decide) (by decide) (by decide) ?_⟩
  intro f ok
  change f∈[(0,1),(2,0),(0,0)] at ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl
  · exact ⟨by decide,last⟩
  · exact ⟨by decide,lastGoodRight75 big⟩
  · exact ⟨by decide,lastGoodCentre75 big⟩

/-- Conditional only: all variation after original Kb2 is accounted for
once the two genuine original-clock roof seats have been proved. -/
theorem namedCentreIfRoofPair75 {t : ℕ} (big : 38≤t) (pair : lastRoofPair75 t) :
    Win (board98 t) (3*t-4) (0,0) (1,0) ((t:ℤ),(t:ℤ)) := by
  obtain ⟨a,b,c,d,e⟩ := firstFiveReplies75 big
  rw [show 3*t-4=(3*t-5)+1 by omega]
  refine ⟨(1,1),(1,0),Or.inl ?_,Or.inr ⟨_,a.1⟩,?_⟩
  · simp [OnBoard,KAdj,board98,abs_le,Prod.ext_iff];omega
  · intro f m
    let g : P45 := (f.1-(t:ℤ),f.2-(t:ℤ))
    have eq : at98 t g=f := by simp [at98,add45,g,Prod.ext_iff]
    have H := (rootFirstBlack97 (by omega) (by simp [board98];omega)).1 m
    change g∈rootFirstOffsets97 at H
    rw [←eq]
    simp only [rootFirstOffsets97,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with z|z|z|z|z|z <;> rw [z]
    · exact ⟨by simp [at98,add45,Prod.ext_iff];omega,a.2⟩
    · exact ⟨by simp [at98,add45,Prod.ext_iff];omega,b.2⟩
    · exact ⟨by simp [at98,add45,Prod.ext_iff];omega,d.2⟩
    · exact ⟨by simp [at98,add45,Prod.ext_iff];omega,e.2⟩
    · exact ⟨by simp [at98,add45,Prod.ext_iff];omega,c.2⟩
    · exact ⟨by simp [at98,add45,Prod.ext_iff];omega,lastReplyIfSeat75 big (lastSeatIfRoofPair75 big pair)⟩

#print axioms lastSeatIfRoofPair75
#print axioms sameSideSlideTooLoose75
#print axioms lastReplyIfSeat75
#print axioms namedCentreIfRoofPair75
end OMA.S_oeis_a225551.SixthRecovery
