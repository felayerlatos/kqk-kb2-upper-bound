import U106DiagData0
import U106DiagData1
import U106DiagData2
import U106Final

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper102 SolUpper105
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false

def diagonalMenu106 (v j c f g : ℤ) : Prop :=
  (g=v-1 ∧ f=g-1 ∧ j=f ∧ c=f+3) ∨
  (g=v-2 ∧ f=g ∧ j=f ∧ c=f+3) ∨
  (g=v-2 ∧ f=g+2 ∧ j=f-2 ∧ c=f+1)

/-- Both sides are real. The two left replies choose West and the
right reply chooses North. All three use the same inherited k. -/
theorem diagonalReceivers106 {n k : ℕ} {v j c f g : ℤ}
    (N : 14≤(n:ℤ) ∧ (k:ℤ)+16≤2*(n:ℤ))
    (G : 9≤f ∧ 9≤g ∧ 16≤(n:ℤ)-1-f-g)
    (budget : 2*f+22≤(k:ℤ) ∧ 2*g+22≤(k:ℤ))
    (which : diagonalMenu106 v j c f g) :
    Win n k (j,v+1) (c,v) (f,g) := by
  rcases which with H|H|H
  · have fit : bridgeFit102 n k (g,f) 9 1 16 22 := by simp [bridgeFit102];omega
    have w := diagHub106_0 fit
    convert swapWin w using 1 <;> simp [add45,Prod.swap,Prod.ext_iff] <;> omega
  · have fit : bridgeFit102 n k (g,f) 9 0 16 22 := by simp [bridgeFit102];omega
    have w := diagHub106_1 fit
    convert swapWin w using 1 <;> simp [add45,Prod.swap,Prod.ext_iff] <;> omega
  · have fit : bridgeFit102 n k (f,g) 9 2 16 22 := by simp [bridgeFit102];omega
    have w := diagHub106_2 fit
    convert w using 1 <;> simp [add45,Prod.ext_iff] <;> omega

def diagReady106 (t : ℕ) (y j c f g : ℤ) : Prop :=
  9≤f ∧ 9≤g ∧ 16≤(board98 t:ℤ)-1-f-g ∧
    2*f+22≤(((t:ℤ)-2+y).toNat:ℤ) ∧ 2*g+22≤(((t:ℤ)-2+y).toNat:ℤ) ∧
    diagonalMenu106 (y+2) j c f g

def finalMissing106 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) →
    3≤c → c<(board98 t:ℤ) → 1≤c-f → c-f≤4 → |j-f|≤3 →
    sw100 (board98 t) c (y+2) f g → 2≤f → (g≠0 ∨ y+2≤6) →
    ¬ northReady106 t y f g → ¬ diagReady106 t y j c f g →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem rootLeftWithRemaining106 {t : ℕ} (large : 16≤t) (tail : finalMissing106 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine rootLeftResidual106 large ?_
  intro y lo hi j c f g W C C1 df df1 lag prop f1 realN nr cash
  by_cases d : diagReady106 t y j c f g
  · obtain ⟨fx,gx,side,cf,cg,pat⟩ := d
    have N : 14≤(board98 t:ℤ) ∧ (((t:ℤ)-2+y).toNat:ℤ)+16≤2*(board98 t:ℤ) := by
      simp [board98]
      omega
    have v := diagonalReceivers106 N ⟨fx,gx,side⟩ ⟨cf,cg⟩ pat
    convert v using 1 <;> simp [Prod.ext_iff] <;> omega
  · exact tail y lo hi j c f g W C C1 df df1 lag prop f1 realN nr d cash

#print axioms diagonalReceivers106
#print axioms rootLeftWithRemaining106
end OMA.S_oeis_a225551.SolUpper106
