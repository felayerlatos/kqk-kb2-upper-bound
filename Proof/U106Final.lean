import U106NorthFlank

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper98 SolUpper100 SolUpper105

def northReady106 (t : ℕ) (y f g : ℤ) : Prop :=
  y+2≤(t:ℤ)-16 ∧ 9≤g ∧ y≤g ∧ 9≤f-g ∧ 10≤(board98 t:ℤ)-1-f-g

/-- Upper106 leaves only deep positions not in an established true-edge
receiver or the scalable true-North flank. This is not an unconditional
win from the first reply. -/
def residual106 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) →
    3≤c → c<(board98 t:ℤ) → 1≤c-f → c-f≤4 → |j-f|≤3 →
    sw100 (board98 t) c (y+2) f g → 2≤f → (g≠0 ∨ y+2≤6) →
    ¬ northReady106 t y f g →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem rootLeftResidual106 {t : ℕ} (large : 16≤t) (tail : residual106 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine rootLeftInner106 large ?_
  intro y lo hi j c f g W C C' df df' lag pos f2 realN pay
  by_cases can : northReady106 t y f g
  · let s : ℤ := (t:ℤ)-2
    let v : ℤ := y+2
    have sz : 14≤s ∧ (board98 t:ℤ)=2*s+3 := by dsimp [s,board98];omega
    obtain ⟨top,depth,lip,L,R⟩ := can
    have vb : 3≤v ∧ v≤s-14 := by dsimp [v,s];omega
    have g0 : 9≤g ∧ v-2≤g ∧ g<v := by
      have cap := pos.2.2.1
      dsimp [v]
      omega
    have a := northFlankFromDeep106 sz vb lag ⟨df,df'⟩ g0 ⟨L,R⟩
    have T : (s+v-2).toNat=((t:ℤ)-2+y).toNat := by dsimp [s,v];omega
    have V : v+1=y+3 := by dsimp [v];omega
    simpa only [T,V] using a
  · exact tail y lo hi j c f g W C C' df df' lag pos f2 realN can pay

#print axioms rootLeftResidual106
end OMA.S_oeis_a225551.SolUpper106
