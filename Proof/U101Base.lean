import U101Eval

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun SolUpper100 StraightTurn
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- No fake side of the 23-by-23 reference window can be used.
All 187 starts outside the old stripes at j=14, on every real n≥31. -/
theorem baseClosed101 {n : ℕ} (big : 31≤n) :
    ∀ x y, sw100 n 18 14 x y → 0<x → 0<y → ¬stripe100 14 x y →
      clockBox100 n 14 x y := by
  intro x y box posx posy notOn
  have limits : x≤17 ∧ y≤13 ∧ x-y≠4 := by
    simpa [sw100] using
      (show x≤17 ∧ y≤13 ∧ x-y≠4 by simp [sw100] at box;omega)
  let i := x.toNat
  let j := y.toNat
  have ix : (i:ℤ)=x := by dsimp [i];omega
  have jy : (j:ℤ)=y := by dsimp [j];omega
  have aims : wantBase101 i j := by
    simp only [wantBase101]
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    intro e
    apply notOn
    simp only [stripe100,Nat.cast_ofNat]
    rcases e with ⟨ee,h⟩|⟨ee,h⟩ <;> omega
  have certified := packedBaseChecked101
  simp only [packedBaseOK101,Bool.and_eq_true] at certified
  obtain ⟨works,rootWorks⟩ := certified
  have selected : checkRoot101 i j=true := List.all_eq_true.mp
    (List.all_eq_true.mp rootWorks i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega))
  have rule : ∀ r a, baseRead101 r=some a → verifyNode101 baseRead101 a=true := by
    intro r a read
    by_cases low : r<baseCount101
    · exact unpackValid101 works (by omega : 0≤r) (by omega) read
    · simp [baseRead101,nodeAt101,low] at read
  cases read : baseRead101 (getRoot101 i j) with
  | none => simp [checkRoot101,aims,read] at selected
  | some a =>
    have loc : a.w=(14,15) ∧ a.q=(18,14) ∧ a.b=((i:ℤ),(j:ℤ)) ∧ a.k≤27 := by
      simpa only [checkRoot101,if_pos aims,read,decide_eq_true_eq] using selected
    obtain ⟨w,q,b,k⟩ := loc
    have ready := policySound101 (by omega : 22<n) rule _ _ read
    rw [w,q,b,ix,jy] at ready
    exact liftBudget ready k

#print axioms packedBaseChecked101
#print axioms baseClosed101
end OMA.S_oeis_a225551.SolUpper101

