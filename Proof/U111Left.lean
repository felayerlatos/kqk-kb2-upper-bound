import U110Band
import U111Ledger

namespace OMA.S_oeis_a225551.SolUpper111
open KnightRun Shared SolUpper98 SolUpper100 SolUpper106 SolUpper107 SolUpper108 SolUpper109 SolUpper110
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000

/-- Keep the older stronger left prefix. Its high roof is already
unconditional. Only the restricted deep residual is carried here. -/
def leftAfterBand111 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) → 3≤c → c<(board98 t:ℤ) →
    1≤c-f → c-f≤4 → |j-f|≤3 → sw100 (board98 t) c (y+2) f g →
    2≤f → (g≠0 ∨ y+2≤6) → ¬ northReady106 t y f g →
    ¬ diagReady106 t y j c f g →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    ¬ pivotReady107 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j f g →
    ¬ hookReady108 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j c f g →
    ¬ namedHigh110 t (y+2) j c f g → ¬ recutBand110 t 3 (y+2) j c f g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem preciseLeft111 {t : ℕ} (big : 16≤t) (u : leftAfterBand111 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  apply rootLeftWithHooks108 big
  intro y yl yh j c f g w cl ch dl dh near old fpos small nr dia cash pv hk
  have eq : recutClock109 ((t:ℤ)-2) (y+2) 3=((t:ℤ)-2+y).toNat := by
    unfold recutClock109
    congr 1 <;> omega
  by_cases named : namedHigh110 t (y+2) j c f g
  · have h := namedHighWin110 (p:=3) (by decide) named
    convert h using 1 <;> simp [eq,Prod.ext_iff] <;> omega
  by_cases b : recutBand110 t 3 (y+2) j c f g
  · have h := recutBandWin110 b
    convert h using 1 <;> simp [eq,Prod.ext_iff] <;> omega
  exact u y yl yh j c f g w cl ch dl dh near old fpos small nr dia cash pv hk named b

/-- Contrasts the original 110 shared interface with the older left
route: there is a concrete residual at height s−1, not an obligation
to re-prove the pre-recut highest two rows. -/
theorem leftLipRequired111 {s : ℕ} (big : 14≤s) (R : leftAfterBand111 (s+2)) :
    Win (2*s+3) (2*s-3) ((s:ℤ),(s:ℤ)) ((s:ℤ)+2,(s:ℤ)-1) ((s:ℤ),(s:ℤ)-2) := by
  let S : ℤ := s
  have ck : (((s+2:ℕ):ℤ)-2+(S-3)).toNat=2*s-3 := by dsimp [S];omega
  have take := R (S-3) (by dsimp [S];omega) (by dsimp [S];omega) S (S+2) S (S-2)
  have h := take (by simp [OnBoard,board98,S];omega)
      (by dsimp [S];omega) (by simp [board98,S];omega)
      (by omega) (by omega) (by simp)
      (by simp [sw100,OnBoard,board98,S];omega) (by dsimp [S];omega)
      (Or.inl (by dsimp [S];omega))
      (by simp [northReady106,S])
      (by rw [diagReady106,ck];dsimp [S];omega)
      (by rw [ck];dsimp [S];omega)
      (by intro h;have f:=h.2.2.2.2.1;omega)
      (by intro h;have f:=h.2.2.2.2.2.2.1;omega)
      (by rintro ⟨a,_,_,hr,hj,_,_,_⟩;omega)
      (by intro h;have f:=h.2.2.1;omega)
  rw [ck] at h
  convert h using 1 <;> simp [board98,S,Prod.ext_iff] <;> omega

#print axioms preciseLeft111
#print axioms leftLipRequired111
end OMA.S_oeis_a225551.SolUpper111
