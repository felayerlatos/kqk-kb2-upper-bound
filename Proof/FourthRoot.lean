import FourthPorts
import U97RootMap

namespace OMA.S_oeis_a225551.FourthRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper97 SolUpper98 SolUpper109 NearWestRecovery
open EdgeBridge (After)
set_option linter.unusedSimpArgs false

private theorem mountWestUp75 {t : ℕ} (big : 38≤t) :
    WMove (board98 t) (1,1) (1,0) (at98 t (-1,1)) (1,1) (at98 t (1,0)) := by
  right
  refine ⟨rfl,?_,?_,?_,(1,1),by decide,t,by omega,?_,?_⟩
  · simp [board98,at98,add45,OnBoard];omega
  · simp [at98,add45,Prod.ext_iff];omega
  · simp [at98,add45,Prod.ext_iff]
  · simp [at98,add45] <;> omega
  · intro j lo hi block
    simp [at98,add45,Prod.ext_iff] at block
    omega

theorem westUpExactMenu75 :
    menu98 (1,0) (-1,1)=[(-2,1),(0,2),(-2,2)] := by decide

/-- Same first-move clock as the other three proved root replies. Unlike a
finite projection, this proof accounts for every true-board black move. -/
theorem fourthReply75 {t : ℕ} (big : 38≤t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,1)) := by
  rw [show 3*t-5=(3*t-6)+1 by omega]
  refine ⟨_,_,mountWestUp75 big,after109 (s:=1) (by omega) (by decide)
    (by decide) (by decide) (by decide) ?_⟩
  intro f m
  rw [westUpExactMenu75] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨by decide,leftNorthWide75 (a:=1) big (by decide) (by decide)⟩
  · exact ⟨by decide,leftNorthWide75 (a:=1) big (by decide) (by decide)⟩
  · exact ⟨by decide,leftNorthWide75 (a:=1) big (by decide) (by decide)⟩

theorem fourthReplyActual75 {t : ℕ} (big : 38≤t) :
    let n := board98 t
    BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) (at98 t (-1,1)) ∧
      Win n (3*t-5) (1,1) (1,0) (at98 t (-1,1)) := by
  dsimp only
  refine ⟨(rootFirstBlack97 (by omega) (by simp [board98];omega)).mpr ?_,fourthReply75 big⟩
  have E : ((at98 t (-1,1)).1-(t:ℤ),(at98 t (-1,1)).2-(t:ℤ))=((-1,1):P45) := by
    simp [at98,add45]
  rw [E]
  decide

theorem firstFourReplies75 {t : ℕ} (big : 38≤t) :
    let n := board98 t
    let checked : P45 → Prop := fun b =>
      BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) (at98 t b) ∧
        Win n (3*t-5) (1,1) (1,0) (at98 t b)
    checked (-1,-1) ∧ checked (-1,0) ∧ checked (1,-1) ∧ checked (-1,1) := by
  dsimp only
  obtain ⟨⟨a,b⟩,c⟩ := firstThreeReplies75 big
  exact ⟨a,b,c,fourthReplyActual75 big⟩

#print axioms fourthReply75
#print axioms firstFourReplies75
end OMA.S_oeis_a225551.FourthRecovery
