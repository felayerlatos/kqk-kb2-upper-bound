import U98Book
import U91Trigger
import SolChase
import SolRing

namespace OMA.S_oeis_a225551.SolUpper98
open KnightRun SolHandoff SolLower45 SolLower90 SolUpper91 SolUpper94 SolUpper97
open EdgeBridge (After)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

private theorem plainGate98 {t k : ℕ} (big : 16≤t) {q : P45}
    (box : box94 8 q) (sum : q.1+q.2≤2) (pay : 3*(t:ℤ)+cost98 false q≤(k:ℤ)) :
    After (board98 t) k (4,4) (at98 t q) (at98 t (anchor98 false q)) := by
  have size : 17<board98 t := by simp [board98];omega
  have a := westDescent (n:=board98 t) (paidChase size) (cornerRing size) k
    ((t:ℤ)+q.1) ((t:ℤ)+q.2)
    (by simp [board98,box94] at *;omega)
    (by simp [box94] at *;omega)
    (by simp [cost98] at *;omega)
  have b : at98 t (anchor98 false q)=((t:ℤ)+q.1-2,(t:ℤ)+q.2-1) := by
    simp [anchor98,at98,add45,Prod.ext_iff] <;> omega
  rw [b]
  exact a

theorem westGate98 {t : ℕ} (big : 16≤t) : Gate98 t := by
  intro m q k box sum pay
  cases m
  · exact plainGate98 big box sum pay
  · have a := plainGate98 (k:=k) (q:=q.swap) big
      (by simp [box94,Prod.swap] at *;omega)
      (by simp [Prod.swap];omega)
      (by simp [cost98,Prod.swap] at pay ⊢;omega)
    have b := viewAfter91 .west a
    have w : view91 (board98 t) .west (4,4)=(4,4) := rfl
    have qq : view91 (board98 t) .west (at98 t q.swap)=at98 t q := by
      simp [view91,at98,add45,Prod.swap]
    have bb : view91 (board98 t) .west (at98 t (anchor98 false q.swap))=
        at98 t (anchor98 true q) := by
      simp [view91,at98,anchor98,add45,Prod.swap]
    simpa only [w,qq,bb] using b

/-- White actually plays this diagonal slide from b1. The head of the
receiver proof is not a free transposition or a stipulated history. -/
theorem southwestMount98 {t : ℕ} (big : 16≤t) :
    WMove (board98 t) (1,1) (1,0) (at98 t (-1,-1)) (1,1) (at98 t (1,0)) := by
  right
  refine ⟨rfl,?_,?_,?_,(1,1),by decide,t,by omega,?_,?_⟩
  · simp [board98,at98,add45,OnBoard];omega
  · simp [at98,add45,Prod.ext_iff];omega
  · simp [at98,add45,Prod.ext_iff]
  · simp [at98,add45] <;> omega
  · intro j lo hi block
    simp [at98,add45,Prod.ext_iff] at block
    omega

/-- All replies after the Southwest first Black move and the legal
queen mount. Each of the three children includes all later replies. -/
theorem southwestAfter98 {t : ℕ} (big : 16≤t) :
    After (board98 t) (3*t-6) (1,1) (at98 t (1,0)) (at98 t (-1,-1)) := by
  apply afterMenu98 big (by omega) (by decide) (by decide) (by decide)
  intro f legal
  change f∈[(-2,-1),(0,-2),(-2,-2)] at legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with rfl|rfl|rfl
  · exact ⟨by decide,validSound98 big (westGate98 big) 6 near1Valid98⟩
  · exact ⟨by decide,validSound98 big (westGate98 big) 6 near2Valid98⟩
  · exact ⟨by decide,validSound98 big (westGate98 big) 6 near0Valid98⟩

theorem kb2Southwest98 {t : ℕ} (big : 16≤t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,-1)) := by
  rw [show 3*t-5=(3*t-6)+1 by omega]
  exact ⟨_,_,southwestMount98 big,southwestAfter98 big⟩

/-- A domain-wide closure of one of the five previously uncovered
first Black replies, with the original budget after Kb2. -/
theorem kb2SouthwestActual98 {t : ℕ} (big : 16≤t) :
    let n := board98 t
    let b := at98 t (-1,-1)
    BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) b ∧
    upperT90 n=3*t-4 ∧ Win n (upperT90 n-1) (1,1) (1,0) b := by
  dsimp only
  have clock : upperT90 (board98 t)=3*t-4 := by simp [upperT90,board98];omega
  refine ⟨(rootFirstBlack97 (by omega) (by simp [board98];omega)).2 ?_,clock,?_⟩
  · have eq : ((at98 t (-1,-1)).1-(t:ℤ),(at98 t (-1,-1)).2-(t:ℤ))=((-1,-1):P45) := by
      simp [at98,add45,Prod.ext_iff]
    rw [eq]
    decide
  · rw [clock,show 3*t-4-1=3*t-5 by omega]
    exact kb2Southwest98 big

#print axioms westGate98
#print axioms southwestAfter98
#print axioms kb2Southwest98
#print axioms kb2SouthwestActual98
end OMA.S_oeis_a225551.SolUpper98
