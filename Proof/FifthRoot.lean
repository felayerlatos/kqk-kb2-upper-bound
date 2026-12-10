import FifthSouth

namespace OMA.S_oeis_a225551.FifthRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper97 SolUpper98 SolUpper109 FourthRecovery
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

private theorem mountMiddleUp75 {t : ℕ} (big : 38≤t) :
    WMove (board98 t) (1,1) (1,0) (at98 t (0,1)) (1,1) (at98 t (2,1)) := by
  right
  refine ⟨rfl,?_,?_,?_,(1,1),by decide,t+1,by omega,?_,?_⟩
  · simp [board98,at98,add45,OnBoard];omega
  · simp [at98,add45,Prod.ext_iff];omega
  · simp [at98,add45,Prod.ext_iff]
  · simp [at98,add45] <;> omega
  · intro j lo hi block
    simp [at98,add45,Prod.ext_iff] at block
    omega

private theorem northMiddle75 {t : ℕ} (big : 38≤t) {b : P45} (B : northSector 2 b) :
    Goal109 t ⟨1,7,(2,0),b⟩ :=
  rightNorthWide75 (a:=1) big (by decide) B

/-- Four exact children of the first queen mount all use the same vertical
queen move. Local certificates cover the complete real Black menu. -/
private theorem middleChild_0 {t : ℕ} (big : 38≤t) :
    Goal109 t ⟨1,6,(2,1),(0,2)⟩ :=
  oneStep109 (by omega) (u:=some (2,0)) (F:=[(1,2),(-1,2),(0,3),(0,1),(1,3),(-1,1)]) (by decide)
    ⟨northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),True.intro⟩

private theorem middleChild_1 {t : ℕ} (big : 38≤t) :
    Goal109 t ⟨1,6,(2,1),(0,0)⟩ :=
  oneStep109 (by omega) (u:=some (2,0)) (F:=[(0,1),(0,-1),(-1,1),(-1,-1)]) (by decide)
    ⟨northMiddle75 big (by decide),earlyCheckSouthB109 (by omega),northMiddle75 big (by decide),earlyCheckSouthA109 (by omega),True.intro⟩

private theorem middleChild_2 {t : ℕ} (big : 38≤t) :
    Goal109 t ⟨1,6,(2,1),(-1,2)⟩ :=
  oneStep109 (by omega) (u:=some (2,0)) (F:=[(-2,2),(-1,1),(0,3),(0,1),(-2,3),(-2,1)]) (by decide)
    ⟨northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),northMiddle75 big (by decide),True.intro⟩

private theorem middleChild_3 {t : ℕ} (big : 38≤t) :
    Goal109 t ⟨1,6,(2,1),(-1,0)⟩ :=
  oneStep109 (by omega) (u:=some (2,0)) (F:=[(-1,1),(-1,-1),(0,1),(0,-1),(-2,1),(-2,-1)]) (by decide)
    ⟨northMiddle75 big (by decide),earlyCheckSouthA109 (by omega),northMiddle75 big (by decide),earlyCheckSouthB109 (by omega),northMiddle75 big (by decide),southResidual75 big,True.intro⟩

theorem fifthReply75 {t : ℕ} (big : 38≤t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (0,1)) := by
  rw [show 3*t-5=(3*t-6)+1 by omega]
  refine ⟨_,_,mountMiddleUp75 big,after109 (s:=1) (by omega) (by decide) (by decide)
    (by decide) (by decide) ?_⟩
  intro f m
  change f∈[(0,2),(0,0),(-1,2),(-1,0)] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨by decide,middleChild_0 big⟩
  · exact ⟨by decide,middleChild_1 big⟩
  · exact ⟨by decide,middleChild_2 big⟩
  · exact ⟨by decide,middleChild_3 big⟩

theorem fifthReplyActual75 {t : ℕ} (big : 38≤t) :
    let n := board98 t
    BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) (at98 t (0,1)) ∧
      Win n (3*t-5) (1,1) (1,0) (at98 t (0,1)) := by
  dsimp only
  refine ⟨(rootFirstBlack97 (by omega) (by simp [board98];omega)).mpr ?_,fifthReply75 big⟩
  have E : ((at98 t (0,1)).1-(t:ℤ),(at98 t (0,1)).2-(t:ℤ))=((0,1):P45) := by
    simp [at98,add45]
  rw [E]
  decide

theorem firstFiveReplies75 {t : ℕ} (big : 38≤t) :
    let n := board98 t
    let checked : P45 → Prop := fun b =>
      BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) (at98 t b) ∧
        Win n (3*t-5) (1,1) (1,0) (at98 t b)
    checked (-1,-1) ∧ checked (-1,0) ∧ checked (1,-1) ∧ checked (-1,1) ∧ checked (0,1) := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := firstFourReplies75 big
  exact ⟨a,b,c,d,fifthReplyActual75 big⟩

#print axioms fifthReply75
#print axioms firstFiveReplies75
end OMA.S_oeis_a225551.FifthRecovery
