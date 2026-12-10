import U110Joint

namespace OMA.S_oeis_a225551.SolUpper110
open KnightRun Shared SolUpper98 SolUpper100 SolUpper109
set_option linter.unnecessarySeqFocus false

/-- No constraint on the difference of the true-edge distances.
The same opening offsets and the same accounting suffice. -/
theorem fixedOffsets110 {n k : ℕ} {x y : ℤ}
    (space : 3*(k:ℤ)+84<4*(n:ℤ))
    (west : 7≤x) (north : 7≤y) (cash : 4*(x+y)+33≤3*(k:ℤ)) :
    Win n k (x,y+6) (x+2,y+5) (x,y) := by
  obtain ⟨⟨di,dr,dw,dq⟩,_⟩ := verifiedStarts110
  have w := translatedReceiver110 (i:=driftRoot110) space di west north (by rw [dr];omega)
  rw [dw,dq] at w
  simpa [shift110] using w

/-- A width-growing recut band in addition to the named diagonal.
This is a receiver condition, not an assertion of root reachability. -/
def recutBand110 (t p : ℕ) (v j c f g : ℤ) : Prop :=
  j=f ∧ c=f+2 ∧ v=g+5 ∧ 7≤f ∧ 7≤g ∧
  3*(recutClock109 ((t:ℤ)-2) v (p:ℤ):ℤ)+84<4*(board98 t:ℤ) ∧
  4*(f+g)+33≤3*(recutClock109 ((t:ℤ)-2) v (p:ℤ):ℤ)

theorem recutBandWin110 {t p : ℕ} {v j c f g : ℤ} (band : recutBand110 t p v j c f g) :
    Win (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) (j,v+1) (c,v) (f,g) := by
  obtain ⟨rfl,rfl,rfl,west,north,room,cash⟩ := band
  have q := fixedOffsets110 room west north cash
  convert q using 1 <;> simp [Prod.ext_iff] <;> omega

theorem rightBandCriterion110 {t : ℕ} {v f g : ℤ}
    (wide : 33≤t) (vMax : v≤(t:ℤ)-3) (v0 : v=g+5)
    (west : 7≤f) (north : 7≤g) (cash : 4*f+g+33≤3*(t:ℤ)) :
    recutBand110 t 4 v f (f+2) f g := by
  have h : (recutClock109 ((t:ℤ)-2) v ((4:ℕ):ℤ):ℤ)=(t:ℤ)+g := by
    unfold recutClock109
    omega
  unfold recutBand110
  rw [h]
  unfold board98
  omega

-- These are the updated interfaces once the broader band is removed too.
def sharedBandRemainder110 (t p : ℕ) : Prop :=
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
      ¬ namedHigh110 t v j c f g → ¬ recutBand110 t p v j c f g →
      Win (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) (j,v+1) (c,v) (f,g))

theorem fillBand110 {t p : ℕ} (remainder : sharedBandRemainder110 t p) :
    sharedRemainder110 t p := by
  refine ⟨remainder.1,?_⟩
  intro v j c f g vl vh wb cl ch dl dh near box old notNamed
  by_cases band : recutBand110 t p v j c f g
  · exact recutBandWin110 band
  · exact remainder.2 v j c f g vl vh wb cl ch dl dh near box old notNamed band

theorem eastWithBandRemainder110 {t : ℕ} (big : 16≤t) (R : sharedBandRemainder110 t 4) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) :=
  eastWithRemainder110 big (fillBand110 R)

theorem leftWithBandRemainder110 {t : ℕ} (big : 16≤t) (R : sharedBandRemainder110 t 3) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) :=
  leftWithRemainder110 big (fillBand110 R)

#print axioms fixedOffsets110
#print axioms rightBandCriterion110
#print axioms eastWithBandRemainder110
#print axioms leftWithBandRemainder110
end OMA.S_oeis_a225551.SolUpper110
