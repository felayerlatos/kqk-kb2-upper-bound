import U110High

namespace OMA.S_oeis_a225551.SolUpper110
open KnightRun Shared SolUpper98 SolUpper100 SolUpper109
set_option linter.unnecessarySeqFocus false

def namedHigh110 (t : ℕ) (v j c f g : ℤ) : Prop :=
  ∃ a : ℕ, 3≤a ∧ t=4*a+4 ∧
    v=2*(a:ℤ)+2 ∧ j=2*(a:ℤ)-2 ∧
    c=2*(a:ℤ) ∧ f=2*(a:ℤ)-2 ∧ g=2*(a:ℤ)-3

theorem recutHighClock110 {a p : ℕ} (a0 : 3≤a) (hp : 3≤p ∧ p≤4) :
    recutClock109 (((4*a+4 : ℕ):ℤ)-2) (2*(a:ℤ)+2) (p:ℤ) = 6*a+(5-p) := by
  unfold recutClock109
  omega

theorem namedHighWin110 {t p : ℕ} {v j c f g : ℤ} (hp : 3≤p ∧ p≤4)
    (named : namedHigh110 t v j c f g) :
    Win (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) (j,v+1) (c,v) (f,g) := by
  obtain ⟨a,ha,rfl,rfl,rfl,rfl,rfl,rfl⟩ := named
  rw [recutHighClock110 ha hp]
  have h := highDiagTight110 ha
  have m : 6*a+1≤6*a+(5-p) := by omega
  dsimp only at h
  convert liftBudget h m using 1 <;> simp [board98,Prod.ext_iff] <;> omega

/-- Same remaining hypotheses as upper109, except that its recut
premise no longer asks for the named shared family. The pre-recut
high roof and all other uncovered recuts remain explicit. -/
def sharedRemainder110 (t p : ℕ) : Prop :=
  (∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
      x-((p:ℤ)-2)≤i → i≤x+1 →
      sw100 (board98 t) ((t:ℤ)-2+(p:ℤ)) ((t:ℤ)-2) x y →
      0<x → (t:ℤ)-4≤y →
      Win (board98 t) (arriveClock109 t p) (i,(t:ℤ)-1)
        ((t:ℤ)-2+(p:ℤ),(t:ℤ)-2) (x,y)) ∧
  (∀ v j c f g : ℤ, 3≤v → v≤(t:ℤ)-3 → OnBoard (board98 t) (j,v+1) →
      3≤c → c<board98 t → 1≤c-f → c-f≤4 → |j-f|≤4 →
      sw100 (board98 t) c v f g →
      recutOpen109 (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) v j c f g →
      ¬ namedHigh110 t v j c f g →
      Win (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) (j,v+1) (c,v) (f,g))

theorem fillShared110 {t p : ℕ} (hp : 3≤p ∧ p≤4) (rem : sharedRemainder110 t p) :
    sharedRemainder109 t p := by
  refine ⟨rem.1,?_⟩
  intro v j c f g vl vh wb cl ch dl dh close box old
  by_cases h : namedHigh110 t v j c f g
  · exact namedHighWin110 hp h
  · exact rem.2 v j c f g vl vh wb cl ch dl dh close box old h

theorem eastWithRemainder110 {t : ℕ} (big : 16≤t) (R : sharedRemainder110 t 4) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) :=
  eastWithShared109 big (fillShared110 (by decide) R)

theorem leftWithRemainder110 {t : ℕ} (big : 16≤t) (R : sharedRemainder110 t 3) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) :=
  leftWithShared109 big (fillShared110 (by decide) R)

#print axioms recutHighClock110
#print axioms namedHighWin110
#print axioms eastWithRemainder110
#print axioms leftWithRemainder110
end OMA.S_oeis_a225551.SolUpper110
