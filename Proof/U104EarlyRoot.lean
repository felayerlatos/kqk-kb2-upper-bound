import U98Gap

namespace OMA.S_oeis_a225551.SolUpper104
open KnightRun SolLower45 SolLower90 SolUpper94 SolUpper98
open EdgeBridge (After)
set_option maxHeartbeats 6400000

local macro "root104" : tactic =>
  `(tactic| (simp [board98,at98,add45,OnBoard,Prod.ext_iff,box94] at * <;> omega))

/-- Old selected approaches reach the common seat only after checking
this strictly earlier choice. The two menus already share a real
state, with the king still at (1,1). -/
theorem earlierRootMenus104 {t : ℕ} (big : 16≤t) :
    (∀ f : P45, BMove (board98 t) (1,1) (at98 t (2,1)) (at98 t (-1,0)) (at98 t f) ↔
      f∈[(0,0),(-2,0),(-1,-1),(-2,-1)]) ∧
    (∀ f : P45, BMove (board98 t) (1,1) (at98 t (2,1)) (at98 t (1,-1)) (at98 t f) ↔
      f∈[(1,-2),(0,0),(0,-2)]) ∧ upperT90 (board98 t)-2=3*t-6 := by
  refine ⟨?_,?_,by simp [upperT90,board98];omega⟩
  · intro f
    rw [menuCorrect98 big (by decide) (by decide) (by decide)]
    rw [show menu98 (2,1) (-1,0)=[(0,0),(-2,0),(-1,-1),(-2,-1)] by decide]
  · intro f
    rw [menuCorrect98 big (by decide) (by decide) (by decide)]
    rw [show menu98 (2,1) (1,-1)=[(1,-2),(0,0),(0,-2)] by decide]

/-- The adjacent root reply can try the already-proved SW launch.
Only the shared low child inherits the SW all-reply certificate.
On the other root reply the same queen mount permits capture. -/
theorem earlierWestChoice104 {t : ℕ} (big : 16≤t) :
    WMove (board98 t) (1,1) (1,0) (at98 t (-1,0)) (1,1) (at98 t (1,0)) ∧
    (∀ f : P45, BMove (board98 t) (1,1) (at98 t (1,0)) (at98 t (-1,0)) (at98 t f) ↔
      f∈[(-1,1),(-1,-1),(-2,1),(-2,-1)]) ∧
    Win (board98 t) (3*t-6) (1,1) (at98 t (1,0)) (at98 t (-2,-1)) ∧
    BMove (board98 t) (1,1) (at98 t (1,0)) (at98 t (1,-1)) (at98 t (1,0)) := by
  refine ⟨?_,?_,?_,?_⟩
  · right
    refine ⟨rfl,by root104,by root104,by root104,(1,1),by decide,t,by omega,by root104,?_⟩
    intro j j0 jt blocked
    root104
  · intro f
    rw [menuCorrect98 big (by decide) (by decide) (by decide)]
    rw [show menu98 (1,0) (-1,0)=[(-1,1),(-1,-1),(-2,1),(-2,-1)] by decide]
  · exact ((southwestAfter98 big).2 _ ((menuCorrect98 big (by decide) (by decide)
      (by decide)).2 (by decide : ((-2,-1):P45)∈menu98 (1,0) (-1,-1)))).2
  · exact (menuCorrect98 big (by decide) (by decide) (by decide)).2 (by decide)

#print axioms earlierRootMenus104
#print axioms earlierWestChoice104
end OMA.S_oeis_a225551.SolUpper104
