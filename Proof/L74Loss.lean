import L74Reach

namespace OMA.S_oeis_a225551.SolLower74
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73
open private legalOff57 from L57Vane
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "finish74" : tactic =>
  `(tactic| (simp [atL74,DefenseLine,OnBoard,add45,sub45,KAdj,Apart,abs_le,Prod.ext_iff,close57,
    OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart,sideDist42,hot74,uf71] at * <;> omega))

/-- The exact loss rules out even the East face alone. Neither
a miss in the shelf atlas nor a restriction on the other three
sides is used. Black has one reply, then two, both outside. -/
theorem namedEastFails74 {l k : ℕ} (big : 9≤l) (clock : 2≤k) :
    ¬Keep45 (2*l+1) (fun p => p.1≤(l:ℤ)+4) (qOld74 l) k (wCold74 l) (bCold74 l) := by
  intro hold
  have two := shortenKeep73 clock hold
  let U := atL74 l (3,-2)
  have _onU : OnBoard (2*l+1) U := by dsimp [U]; finish74
  obtain ⟨f,rep,h⟩ := two.2 U (by dsimp [U]; finish74) (by dsimp [U]; finish74) (by dsimp [U]; finish74)
  have only := classifyLocal69 (by decide : replies69 (3,-2) (2,2) (3,0) [(4,1)]=true) rep
  have ff : atL74 l (4,1)=f := by
    have key : sub45 ((l:ℤ),(l:ℤ)) f=(4,1) := by simpa using only
    exact by simpa only [key] using (addSub61 ((l:ℤ),(l:ℤ)) f)
  have neq : f≠qOld74 l := by rw [←ff]; finish74
  have one := h.resolve_left neq
  rw [←ff] at one
  let V := atL74 l (2,-1)
  have _onV : OnBoard (2*l+1) V := by dsimp [V]; finish74
  obtain ⟨g,rr,claim⟩ := one.2 V (by dsimp [U,V]; finish74) (by dsimp [V]; finish74) (by dsimp [V]; finish74)
  have who := classifyLocal69 (by decide : replies69 (2,-1) (2,2) (4,1) [(5,0),(5,1)]=true) rr
  have prohibit : (l:ℤ)+4<g.1 := by
    have hh : sub45 ((l:ℤ),(l:ℤ)) g=(5,0) ∨ sub45 ((l:ℤ),(l:ℤ)) g=(5,1) := by simpa using who
    rcases hh with a|a <;> finish74
  have nq : g≠qOld74 l := by intro eg; rw [eg] at prohibit; finish74
  have yes : g.1≤(l:ℤ)+4 := claim.resolve_left nq
  omega

private theorem namedOne74 {l : ℕ} (big : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (hot74 l 3)) (qOld74 l) 1 (wCold74 l) (bCold74 l) := by
  have here : floors45 (2*l+1) (hot74 l 3) (bCold74 l) := by intro s; cases s <;> finish74
  refine ⟨here,?_⟩
  intro U _ _ safe
  have choice : ¬close57 (atL74 l (3,-1)) U ∨ ¬close57 (atL74 l (4,1)) U := by
    by_contra! none
    finish74
  rcases choice with a|a
  · have r : BMove (2*l+1) U (qOld74 l) (bCold74 l) (atL74 l (3,-1)) ∧
        atL74 l (3,-1)≠qOld74 l := legalOff57 (by finish74) (by finish74) a (by finish74)
    exact ⟨_,r.1,Or.inr (by intro s; cases s <;> finish74)⟩
  · have r : BMove (2*l+1) U (qOld74 l) (bCold74 l) (atL74 l (4,1)) ∧
        atL74 l (4,1)≠qOld74 l := legalOff57 (by finish74) (by finish74) a (by finish74)
    exact ⟨_,r.1,Or.inr (by intro s; cases s <;> finish74)⟩

theorem namedColdClock74 {l k : ℕ} (big : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (hot74 l 3)) (qOld74 l) k (wCold74 l) (bCold74 l) ↔ k≤1 := by
  constructor
  · intro h
    by_contra! c
    exact namedEastFails74 big c (weakenKeep72 (fun f h => by
      have hE := h .east
      finish74) h)
  · intro h
    exact shortenKeep73 h (namedOne74 big)

theorem namedAtOriginalClock74 {l T : ℕ} (big : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (hot74 l 3)) (qOld74 l)
      (T-(l+4)) (wCold74 l) (bCold74 l) ↔ T≤l+5 := by
  rw [namedColdClock74 big]
  omega


/-- The named warm repair has the same original King and Queen
counts, not merely an independently reachable warm seat. -/
theorem namedAvoidRoot74 {l k : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+2) 2 (wCold74 l) (qOld74 l) (bAvoid74 l) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (hot74 l 3)) (qOld74 l) k (wCold74 l) (bAvoid74 l) := by
  have alt := namedAlternate74 (k:=k) big
  have tail := (forgetLow74 (namedPre74 big)).king (namedLastK74 big) alt.1 alt.2.1
  have init := nFirstRep74 big
  have root : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) (qFirst74 l) (qSeed74 l) :=
    .queen .nil (nFirst74 big) (by finish74) init.1 init.2
  exact ⟨by simpa using joinTrace70 root tail,alt.2.2⟩

#print axioms namedAvoidRoot74
#print axioms namedEastFails74
#print axioms namedColdClock74
#print axioms namedAtOriginalClock74
end OMA.S_oeis_a225551.SolLower74
