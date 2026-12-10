module
public import L38Bridge
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower38
open KnightRun Shared SolLower1
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] at * <;> omega))

/-- Qc1 is an entire rank-ray class. Only the landing file equal
to the reserved pair's file is excluded. -/
theorem rankSeed38 {n : ℕ} {L c : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (file : 2≤c ∧ c≤2*L) (off : c≠L+2) :
    WMove n (0,0) (1,0) (orig38 L) (0,0) (c,0) ∧
    BMove n (0,0) (c,0) (orig38 L) (outer38 L) ∧
    Pair38 n (2*L+4) (L+3) (c,0) (outer38 L) := by
  refine ⟨?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by geo,by geo,by geo,(1,0),by decide,(c-1).toNat,by omega,?_,?_⟩
    · simp
      omega
    · intro j lo hi block
      rcases block with w|b <;> geo
  · exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
  · exact ⟨partner38 L,by geo,by geo,by geo,by geo,by geo,by geo,by geo,by geo⟩

theorem rankSameLine38 {n k : ℕ} {L c : ℤ} (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (file : 2≤c ∧ c≤2*L) (off : c≠L+2)
    (win : Win n k (0,0) (c,0) (outer38 L)) :
    ∃ e : PairExit38 n L 3 (0,0) (c,0) (outer38 L) k,
      (High38 n e.b ∧ 3*L-5≤((1+k:ℕ):ℤ)) ∨
      (¬pairMode38 L e.w e.b ∧ 5*L-6+(e.z:ℤ)≤2*((1+k:ℕ):ℤ)) := by
  have init : Pair38 n (2*L+4) (L+3+((0:ℕ):ℤ)) (c,0) (outer38 L) := by
    simpa using (rankSeed38 board big file off).2.2
  have ex : Nonempty (PairExit38 n L 3 (0,0) (c,0) (outer38 L) k) := by
    simpa only [Nat.zero_add] using followPair38 board big RootLine38.nil
      (by geo) (by geo) (by geo) init win
  obtain ⟨e⟩ := ex
  have hd := rootLineCaps38 e.path
  have time := e.time
  have wc : e.w.1≤(e.j:ℤ) ∧ e.w.2≤(e.j:ℤ) := by
    exact ⟨by simpa using hd.1,by simpa using hd.2.1⟩
  refine ⟨e,?_⟩
  rcases e.stop with high|near
  · have cs := highCredit38 wall board big wc high e.onB e.pair e.tail
    exact Or.inl ⟨high,by omega⟩
  · have cs := contactCredit38 inside board big (by omega) wc near e.onB e.onQ e.gap e.pair e.tail
    exact Or.inr ⟨near,by omega⟩

theorem rankChoice38 {n k T : ℕ} {L c : ℤ} (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (file : 2≤c ∧ c≤2*L) (off : c≠L+2)
    (paid : 1+k≤T)
    (rem : ∀ F, BMove n (0,0) (c,0) (orig38 L) F → F≠(c,0) ∧ Win n k (0,0) (c,0) F) :
    5*L-6≤2*(T:ℤ) := by
  have rep := (rankSeed38 board big file off).2.1
  obtain ⟨e,h|h⟩ := rankSameLine38 inside wall board big file off (rem _ rep).2
  · have l := h.2
    omega
  · have l := h.2
    omega

/-- Exact residual alternatives for a putative sub-conjecture
Qc1 finish. The costly contact branch is eliminated without
charging any move from another defence. -/
theorem qc1EarlyShape38 {n k : ℕ} {L : ℤ} (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (early : (k:ℤ)≤3*L-3)
    (win : Win n k (0,0) (2,0) (outer38 L)) :
    ∃ e : PairExit38 n L 3 (0,0) (2,0) (outer38 L) k,
      (High38 n e.b ∧ 3*L-5≤((1+k:ℕ):ℤ)) ∨
      (¬pairMode38 L e.w e.b ∧ (e.z:ℤ)≤L+2) := by
  obtain ⟨e,h|h⟩ := qc1SameLine38 inside wall board big win
  · exact ⟨e,Or.inl h⟩
  · rcases h with ⟨near,low⟩
    exact ⟨e,Or.inr ⟨near,by omega⟩⟩

#print axioms rankSeed38
#print axioms rankChoice38
#print axioms qc1EarlyShape38
end OMA.S_oeis_a225551.SolLower38
