import L89MaskClock
import L89Shots
import L89Upstream

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower69
  SolLower71 SolLower72 SolLower85 SolLower87 SolLower88

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1900000

private theorem centreSide89 (l : ℕ) (e : Side42) :
    sideDist42 (2*l+1) e (loc72 l (0,0))=(l:ℤ) := by
  cases e <;> simp [sideDist42,loc72,pt71,diagC69,add45] <;> omega

/-- At the real centred deep seat, every legal Queen move on
the full board admits a Black reply defending the actual clock.
The bad ray is the sole ray class needing the dynamic mask;
this result makes NO claim if White moves king first. -/
theorem centreEveryQueen89 {l k j z p : ℕ} {M R : R45}
    (size : 13≤l) (lo : -1≤(k:ℤ)-l) (cap : 2*(k:ℤ)+6≤3*(l:ℤ))
    (st : Start (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)))
    (book : Bill68 M (uf71 ((l:ℤ)-3)) R z p) :
    ∀ Q,WMove (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) (loc72 l (0,0)) Q →
      ∃ f,BMove (2*l+1) (loc72 l (0,0)) Q (loc72 l (1,2)) f ∧
        (f=Q ∨ ¬Win (2*l+1) k (loc72 l (0,0)) Q f) := by
  intro Q mv
  by_cases eq : Q=loc72 l badRayQ89
  · subst Q
    have good := replayBadRay89 (j:=j) (by omega) lo (by omega) book st mv
    exact ⟨loc72 l (0,3),good.1.black,Or.inr (CheapClosed88.notWin good.2)⟩
  · obtain ⟨f,rep,opt⟩ := allOtherShots89 (k:=k) size mv eq
    by_cases take : f=Q
    · exact ⟨f,rep,Or.inl take⟩
    · have hold := opt.resolve_left take
      have post := stepStart st mv rep take
      have depth (s : Side42) : 2*((k:ℤ)-l)+3≤uf71 ((l:ℤ)-3) s := by
        unfold uf71
        omega
      have room : width45 (2*l+1) (uf71 ((l:ℤ)-3)) := by
        simp [width45,uf71]
        omega
      have clk : ClockSlack88 (2*l+1) k ((k:ℤ)-l) (loc72 l (0,0)) f := by
        intro s _
        rw [centreSide89]
        omega
      have bd : 2≤2*l+1 := by omega
      exact ⟨f,rep,Or.inr (clockSlackCut88 bd lo depth room clk hold post)⟩

theorem centreStart89 {l : ℕ} (size : 13≤l) :
    Start (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) := by
  have clear : ¬DefenseLine (1,0) (loc72 l (1,2)) := by
    simp [DefenseLine,loc72,pt71,diagC69,add45]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked clear⟩ <;>
    simp [loc72,pt71,diagC69,add45,OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega

/-- Reachability is a real diagonal line, not universal
coverage of White's earlier choices. Here T=L+1+k, so
the literal branch cap is 2*T+4 ≤ 5*L. -/
theorem realCentreQueenCut89 {l k T : ℕ} (size : 13≤l) (clock : T=l+1+k)
    (lo : -1≤(k:ℤ)-l) (guard : 2*(T:ℤ)+4≤5*(l:ℤ)) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) l 0
      ((l:ℤ),(l:ℤ)) (1,0) (loc72 l deepB85) ∧
    ∀ Q,WMove (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) (loc72 l (0,0)) Q →
      ∃ f,BMove (2*l+1) (loc72 l (0,0)) Q (loc72 l (1,2)) f ∧
        (f=Q ∨ ¬Win (2*l+1) k (loc72 l (0,0)) Q f) := by
  have emptyBook : Bill68 (uf71 ((l:ℤ)-3)) (uf71 ((l:ℤ)-3)) (uf71 0) 0 0 := by
    simp [Bill68,total68,uf71]
  exact ⟨diagRealCross89 (by omega),
    centreEveryQueen89 (j:=l) size lo (by omega) (centreStart89 size) emptyBook⟩

theorem queenCut26589 :
    RootLine38 265 (0,0) (1,0) (orig38 132) 132 0 (132,132) (1,0) (133,134) ∧
    ∀ Q,WMove 265 (132,132) (1,0) (133,134) (132,132) Q →
      ∃ f,BMove 265 (132,132) Q (133,134) f ∧
        (f=Q ∨ ¬Win 265 195 (132,132) Q f) :=
  realCentreQueenCut89 (l:=132) (k:=195) (T:=328) (by decide) rfl (by decide) (by decide)

#print axioms centreEveryQueen89
#print axioms realCentreQueenCut89
#print axioms queenCut26589
end OMA.S_oeis_a225551.SolLower89
