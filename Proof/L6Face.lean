module
public import L6Splice
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower6
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false
-- Port only the unit-square mate and discovered-check facts from EdgeTime
-- and FinalQueen to the compact rules already in this proof tree.

theorem edgeTime_blocked {n : ℕ} {w q b s : ℤ × ℤ}
    (hno : ∀ s, ¬ BMove n w q b s) (hb : OnBoard n s) (ha : KAdj b s)
    (hs : s = q ∨ ¬ DefenseLine q s) :
    |s.1 - w.1| ≤ 1 ∧ |s.2 - w.2| ≤ 1 := by
  by_cases hEq : s = w
  · subst s
    simp
  · by_cases hka : KAdj s w
    · exact hka.2
    · rcases hs with hq | hsafe
      · exact (hno s ⟨hb, ha, hEq, hka, Or.inl hq⟩).elim
      · exact (hno s ⟨hb, ha, hEq, hka, Or.inr (centre_not_attacked hsafe)⟩).elim

private theorem edgeTime_attack_claim {w q s : ℤ × ℤ} (h : Attacked w q s) :
    s ≠ q ∧ DefenseLine q s := by
  rcases h with ⟨d, hd, k, hk, rfl, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hp : (1 : ℤ) ≤ (k : ℤ) := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DefenseLine, Prod.ext_iff] <;> omega

private theorem twoOnFile {qx qy f y : ℤ}
    (far : qx+2≤f ∨ f+2≤qx)
    (lo : DefenseLine (qx,qy) (f,y))
    (hi : DefenseLine (qx,qy) (f,y+1)) : False := by
  simp only [DefenseLine] at lo hi
  rcases lo with h|h|h|h <;> rcases hi with g|g|g|g <;> omega

private theorem twoOnRank {qx qy f x : ℤ}
    (far : qy+2≤f ∨ f+2≤qy)
    (lo : DefenseLine (qx,qy) (x,f))
    (hi : DefenseLine (qx,qy) (x+1,f)) : False := by
  simp only [DefenseLine] at lo hi
  rcases lo with h|h|h|h <;> rcases hi with g|g|g|g <;> omega

private theorem edgeTime_queen_unit_box {qx qy x y : ℤ}
    (h00 : DefenseLine (qx,qy) (x,y))
    (h01 : DefenseLine (qx,qy) (x,y+1))
    (h10 : DefenseLine (qx,qy) (x+1,y))
    (h11 : DefenseLine (qx,qy) (x+1,y+1)) :
    (qx=x ∨ qx=x+1) ∧ (qy=y ∨ qy=y+1) := by
  constructor
  · by_contra h
    have f : qx<x ∨ x+1<qx := by omega
    rcases f with f|f
    · exact twoOnFile (by omega) h10 h11
    · exact twoOnFile (by omega) h00 h01
  · by_contra h
    have f : qy<y ∨ y+1<qy := by omega
    rcases f with f|f
    · exact twoOnRank (by omega) h01 h11
    · exact twoOnRank (by omega) h00 h10

-- Reuse the unit-box argument for mate_king_coord_bounds without importing the
-- whole KQKResearch module (it shares names with CentreGeometry).
private theorem edgeTime_mate_gap {n : ℕ} {w q b : ℤ × ℤ}
    (hn : 2 ≤ n) (hb : OnBoard n b) (hc : Attacked w q b)
    (hno : ∀ s, ¬ BMove n w q b s) :
    (-2 ≤ w.1 - b.1 ∧ w.1 - b.1 ≤ 2) ∧
    (-2 ≤ w.2 - b.2 ∧ w.2 - b.2 ≤ 2) := by
  apply Classical.byContradiction
  intro hfar
  let x := if b.1 + 1 < (n : ℤ) then b.1 else b.1 - 1
  let y := if b.2 + 1 < (n : ℤ) then b.2 else b.2 - 1
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hb
  have hx : 0 ≤ x ∧ x + 1 < (n : ℤ) ∧ (b.1 = x ∨ b.1 = x + 1) := by
    dsimp [x]
    split <;> omega
  have hy : 0 ≤ y ∧ y + 1 < (n : ℤ) ∧ (b.2 = y ∨ b.2 = y + 1) := by
    dsimp [y]
    split <;> omega
  have corner (s : ℤ × ℤ) (hxs : s.1 = x ∨ s.1 = x + 1)
      (hys : s.2 = y ∨ s.2 = y + 1) : s ≠ q ∧ DefenseLine q s := by
    by_cases hs : s = b
    · subst s
      exact edgeTime_attack_claim hc
    have hBoard : OnBoard n s := by unfold OnBoard; omega
    have hAdj : KAdj b s := ⟨Ne.symm hs, abs_le.mpr (by omega), abs_le.mpr (by omega)⟩
    constructor
    · intro hEq
      obtain ⟨hdx, hdy⟩ := edgeTime_blocked hno hBoard hAdj (Or.inl hEq)
      simp only [abs_le] at hdx hdy
      omega
    · apply Classical.byContradiction
      intro hSafe
      obtain ⟨hdx, hdy⟩ := edgeTime_blocked hno hBoard hAdj (Or.inr hSafe)
      simp only [abs_le] at hdx hdy
      omega
  have h00 := corner (x, y) (Or.inl rfl) (Or.inl rfl)
  have h01 := corner (x, y + 1) (Or.inl rfl) (Or.inr rfl)
  have h10 := corner (x + 1, y) (Or.inr rfl) (Or.inl rfl)
  have h11 := corner (x + 1, y + 1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨hqx, hqy⟩ := edgeTime_queen_unit_box h00.2 h01.2 h10.2 h11.2
  rcases hqx with hqx | hqx <;> rcases hqy with hqy | hqy
  · exact h00.1 (Prod.ext hqx.symm hqy.symm)
  · exact h01.1 (Prod.ext hqx.symm hqy.symm)
  · exact h10.1 (Prod.ext hqx.symm hqy.symm)
  · exact h11.1 (Prod.ext hqx.symm hqy.symm)


theorem realMateGap {n : ℕ} {W Q b : P4} (hn : 2≤n) (hb : OnBoard n b)
    (check : Attacked W Q b) (none : ¬∃ f, BMove n W Q b f) : spread W b≤2 := by
  have adj := edgeTime_mate_gap hn hb check (fun x r => none ⟨x,r⟩)
  simp [spread,abs_le]
  omega

#print axioms realMateGap
end OMA.S_oeis_a225551.SolLower6
