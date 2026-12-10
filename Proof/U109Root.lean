import U109Lower
import U97RootMap

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolLower90 SolUpper94 SolUpper97 SolUpper98 SolUpper104
open EdgeBridge (After)
set_option maxHeartbeats 9250000
set_option linter.unnecessarySeqFocus false

/-- Only the two north replies to the EARLY check are hypotheses.
Both southern replies have complete local certificates. -/
def earlyEastNorth109 (t : ℕ) : Prop :=
  ∀ f : ℤ, f=-1 ∨ f=0 →
    Win (board98 t) (3*t-7) (1,1) (at98 t (2,0)) (at98 t (f,1))

theorem commonEarlyBeforeNorth109 {t : ℕ} (big : 16≤t) (N : earlyEastNorth109 t) :
    Win (board98 t) (3*t-6) (1,1) (at98 t (2,1)) (at98 t (0,0)) := by
  have mv := queen109 (s:=1) (q:=(2,1)) (b:=(0,0)) (u:=(2,0)) big
    (by decide) (by decide) (by decide) (by decide)
  rw [show 3*t-6=(3*t-7)+1 by omega]
  refine ⟨_,_,mv,after109 big (by decide) (by decide) (by decide) (by decide) ?_⟩
  intro f ok
  change f∈[(0,1),(0,-1),(-1,1),(-1,-1)] at ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl
  · exact ⟨by decide,N 0 (Or.inr rfl)⟩
  · exact ⟨by decide,earlyCheckSouthB109 big⟩
  · exact ⟨by decide,N (-1) (Or.inl rfl)⟩
  · exact ⟨by decide,earlyCheckSouthA109 big⟩

/-- The two low replies of the *first* mount are complete, not just
one descendant along the old fixed Kc3--Ke5 prefix. -/
theorem lowerEastMount109 {t : ℕ} (big : 16≤t) {b : P45}
    (seat : b=(0,-2) ∨ b=(1,-2)) :
    Win (board98 t) (3*t-6) (1,1) (at98 t (2,1)) (at98 t b) := by
  rcases seat with rfl|rfl
  · exact earlyLowerA109 big
  · exact earlyLowerB109 big

theorem eastRootBeforeNorth109 {t : ℕ} (big : 16≤t) (north : earlyEastNorth109 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  rw [show 3*t-5=(3*t-6)+1 by omega]
  refine ⟨_,_,eastMount109 big,after109 big (by decide) (by decide) (by decide) (by decide) ?_⟩
  intro f m
  change f∈[(1,-2),(0,0),(0,-2)] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨by decide,earlyLowerB109 big⟩
  · exact ⟨by decide,commonEarlyBeforeNorth109 big north⟩
  · exact ⟨by decide,earlyLowerA109 big⟩

theorem eastRootStatus109 {t : ℕ} (big : 16≤t) (north : earlyEastNorth109 t) :
    let n := board98 t
    let b := at98 t (1,-1)
    BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) b ∧
    upperT90 n=3*t-4 ∧ Win n (upperT90 n-1) (1,1) (1,0) b := by
  dsimp only
  have clock : upperT90 (board98 t)=3*t-4 := by simp [upperT90,board98];omega
  refine ⟨(rootFirstBlack97 (by omega) (by simp [board98];omega)).2 ?_,clock,?_⟩
  · have eq : ((at98 t (1,-1)).1-(t:ℤ),(at98 t (1,-1)).2-(t:ℤ))=((1,-1):P45) := by
      simp [at98,add45]
    rw [eq]
    decide
  · rw [clock,show 3*t-4-1=3*t-5 by omega]
    exact eastRootBeforeNorth109 big north

#print axioms commonEarlyBeforeNorth109
#print axioms lowerEastMount109
#print axioms eastRootBeforeNorth109
#print axioms eastRootStatus109
end OMA.S_oeis_a225551.SolUpper109
