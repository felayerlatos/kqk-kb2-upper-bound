import U111Use

namespace OMA.S_oeis_a225551.SolUpper111
open KnightRun Shared SolUpper98 SolUpper100 SolUpper106 SolUpper107 SolUpper108 SolUpper109 SolUpper110
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

def leftAfterAxis111 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) → 3≤c → c<(board98 t:ℤ) →
    1≤c-f → c-f≤4 → |j-f|≤3 → sw100 (board98 t) c (y+2) f g →
    2≤f → (g≠0 ∨ y+2≤6) → ¬ northReady106 t y f g →
    ¬ diagReady106 t y j c f g →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    ¬ pivotReady107 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j f g →
    ¬ hookReady108 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j c f g →
    ¬ namedHigh110 t (y+2) j c f g → ¬ recutBand110 t 3 (y+2) j c f g →
    ¬ axisReady111 (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g) →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem leftWithAxis111 {t : ℕ} (big : 16≤t) (R : leftAfterAxis111 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  apply preciseLeft111 big
  intro y yl yh j c f g w cl ch dl dh near old fpos small nr dia cash pv hk named band
  by_cases go : axisReady111 (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)
  · exact axisReadyWin111 go
  · exact R y yl yh j c f g w cl ch dl dh near old fpos small nr dia cash pv hk named band go

-- The other root still carries both high and recut responsibilities.
def rightAxisRemaining111 (t : ℕ) : Prop :=
  (∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
      x-((4:ℤ)-2)≤i → i≤x+1 →
      sw100 (board98 t) ((t:ℤ)-2+(4:ℤ)) ((t:ℤ)-2) x y →
      0<x → (t:ℤ)-4≤y →
      ¬ axisReady111 (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1)
        ((t:ℤ)-2+4,(t:ℤ)-2) (x,y) →
      Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1)
        ((t:ℤ)-2+(4:ℤ),(t:ℤ)-2) (x,y)) ∧
  (∀ v j c f g : ℤ, 3≤v → v≤(t:ℤ)-3 → OnBoard (board98 t) (j,v+1) →
      3≤c → c<board98 t → 1≤c-f → c-f≤4 → |j-f|≤4 →
      sw100 (board98 t) c v f g →
      recutOpen109 (board98 t) (recutClock109 ((t:ℤ)-2) v (4:ℤ)) v j c f g →
      ¬ namedHigh110 t v j c f g → ¬ recutBand110 t 4 v j c f g →
      ¬ axisReady111 (board98 t) (recutClock109 ((t:ℤ)-2) v 4) (j,v+1) (c,v) (f,g) →
      Win (board98 t) (recutClock109 ((t:ℤ)-2) v (4:ℤ)) (j,v+1) (c,v) (f,g))

theorem eastWithAxis111 {t : ℕ} (big : 16≤t) (R : rightAxisRemaining111 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  apply eastWithBandRemainder110 big
  refine ⟨?_,?_⟩
  · intro i x y w jl jh box fpos top
    by_cases go : axisReady111 (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1)
        ((t:ℤ)-2+4,(t:ℤ)-2) (x,y)
    · exact axisReadyWin111 go
    · exact R.1 i x y w jl jh box fpos top go
  · intro v j c f g vl vh w cl ch dl dh near box openRecut named band
    by_cases go : axisReady111 (board98 t) (recutClock109 ((t:ℤ)-2) v 4) (j,v+1) (c,v) (f,g)
    · exact axisReadyWin111 go
    · exact R.2 v j c f g vl vh w cl ch dl dh near box openRecut named band go

#print axioms leftWithAxis111
#print axioms eastWithAxis111
end OMA.S_oeis_a225551.SolUpper111
