import U100Port

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun Shared SolLower45 SolUpper98 SolUpper99 SolUpper100
open EdgeBridge (After)
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "topGeo101" : tactic =>
  `(tactic| (simp [sw100,se100,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

/-- A checked top-rim reply cannot climb: the king claims the left
squares while the queen's diagonal claims the only remaining upper square. -/
theorem middleCheckMenu101 {n : ℕ} {s x f g : ℤ} (size : 4≤s ∧ 2*s+3≤n)
    (seat : s≤x ∧ x≤s+1) :
    BMove n (s,s+1) (s+3,s-1) (x,s-1) (f,g) ↔
      g=s-2 ∧ KAdj (x,s-1) (f,g) ∧ f≤s+1 := by
  constructor
  · rintro ⟨on,adj,_,cold,escape⟩
    have neq : (f,g)≠((s+3,s-1):ℤ×ℤ) := by topGeo101
    have diag : ¬ DefenseLine (s+3,s-1) (f,g) :=
      fun r => (escape.resolve_left neq) (Shared.defense_attack_box r neq (Or.inr (by topGeo101)))
    refine ⟨?_,adj,?_⟩ <;> topGeo101
  · rintro ⟨rfl,adj,side⟩
    exact ⟨by topGeo101,adj,by topGeo101,by topGeo101,
      Or.inr (centre_not_attacked (by topGeo101))⟩

/-- Same cost as interior shrink. The top-rim check has two or three
legal Black replies, and none leaks back above the lower roof. -/
theorem middleRimShrink101 {n k : ℕ} {s x : ℤ}
    (size : 4≤s ∧ 2*s+3≤n) (seat : s≤x ∧ x≤s+1)
    (tail : ∀ f g, sw100 n (s+3) (s-1) f g →
       Win n k (s-1,s) (s+3,s-1) (f,g)) :
    Win n (k+1+1) (s,s+1) (s+4,s) (x,s-1) := by
  have q : WMove n (s,s+1) (s+4,s) (x,s-1) (s,s+1) (s+3,s-1) := by
    right
    exact ⟨rfl,by topGeo101,by topGeo101,by topGeo101,
      (-1,-1),by decide,1,by decide,by topGeo101,by intro j lo hi;omega⟩
  have ck : Attacked (s,s+1) (s+3,s-1) (x,s-1) :=
    Shared.defense_attack_box (by topGeo101) (by topGeo101) (Or.inr (by topGeo101))
  refine ⟨_,_,q,Or.inl ck,?_⟩
  rintro ⟨f,g⟩ b
  obtain ⟨rfl,close,side⟩ := (middleCheckMenu101 size seat).1 b
  have band : sw100 n (s+3) (s-1) f (s-2) := by topGeo101
  have king : WMove n (s,s+1) (s+3,s-1) (f,s-2) (s-1,s) (s+3,s-1) := by
    left
    topGeo101
  exact ⟨by topGeo101,⟨_,_,king,swAfter100 (by omega) (by omega) band tail⟩⟩

/-- The next central seat really breaks the same diagonal check: the
adjacent black king takes the queen, irrespective of the clock. -/
theorem nextMiddleCapture101 {n : ℕ} {s : ℤ} (size : 4≤s ∧ 2*s+3≤n) :
    WMove n (s,s+1) (s+4,s) (s+2,s-1) (s,s+1) (s+3,s-1) ∧
    BMove n (s,s+1) (s+3,s-1) (s+2,s-1) (s+3,s-1) := by
  constructor
  · right
    exact ⟨rfl,by topGeo101,by topGeo101,by topGeo101,
      (-1,-1),by decide,1,by decide,by topGeo101,by intro j lo hi;omega⟩
  · exact ⟨by topGeo101,by topGeo101,by topGeo101,by topGeo101,Or.inl rfl⟩

#print axioms middleCheckMenu101
#print axioms middleRimShrink101
#print axioms nextMiddleCapture101
end OMA.S_oeis_a225551.SolUpper101

