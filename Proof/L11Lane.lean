module
public import L11Repair
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem fourHitImpossible {q b : P} (old : ¬DefenseLine q b)
    (L : DefenseLine q (b.1-1,b.2)) (R : DefenseLine q (b.1+1,b.2))
    (D : DefenseLine q (b.1-1,b.2-1)) (E : DefenseLine q (b.1+1,b.2-1)) :
    False := by
  simp [DefenseLine] at *
  by_cases xL : q.1=b.1-1
  · omega
  · by_cases xR : q.1=b.1+1
    · omega
    · omega

private theorem rearFree {q b : P} (old : ¬DefenseLine q b) :
    ∃ f : P, KAdj b f ∧ f.1≤b.1+1 ∧ b.1-1≤f.1 ∧ f.2≤b.2 ∧ b.2-1≤f.2 ∧
      ¬DefenseLine q f := by
  by_cases L : DefenseLine q (b.1-1,b.2)
  · by_cases R : DefenseLine q (b.1+1,b.2)
    · by_cases D : DefenseLine q (b.1-1,b.2-1)
      · by_cases E : DefenseLine q (b.1+1,b.2-1)
        · exact (fourHitImpossible old L R D E).elim
        · exact ⟨_,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,by simp <;> omega,by simp <;> omega,
            by simp <;> omega,by simp <;> omega,E⟩
      · exact ⟨_,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,by simp <;> omega,by simp <;> omega,
          by simp <;> omega,by simp <;> omega,D⟩
    · exact ⟨_,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,by simp <;> omega,by simp <;> omega,
        by simp <;> omega,by simp <;> omega,R⟩
  · exact ⟨_,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,by simp <;> omega,by simp <;> omega,
      by simp <;> omega,by simp <;> omega,L⟩

/-- A zero-charge hinge in its chosen orientation. With room in the
    two transverse columns and one rear row, one of four corners is
    free. The old black square is the new partner of the actual reply. -/
theorem cornerHinge {n : ℕ} {m : ℤ} {W Q b : P}
    (min : 0≤m) (depth : Edge n m b)
    (room : m+1≤b.1 ∧ b.1+m+1<n ∧ m+1≤b.2)
    (quiet : ¬DefenseLine Q b) (gap : b.2+2≤W.2) :
    ∃ f, BMove n W Q b f ∧ Pair n m b.2 Q f := by
  obtain ⟨f,a,l,r,u,d,free⟩ := rearFree quiet
  have on : Edge n m f := by unfold Edge at depth ⊢; omega
  refine ⟨f,replyOffRay ?_ a ?_ free,?_⟩
  · unfold Edge at on
    unfold OnBoard
    omega
  · unfold Apart
    omega
  · refine ⟨b,on,u,free,?_,depth,le_rfl,quiet⟩
    simp [KAdj,abs_le,Prod.ext_iff] at a ⊢
    omega

/-- An aligned eastern seat after a replacement queen is not a
    trap. At an upper penetration in column [1], legality puts White
    two rows ahead of this seat. Turn to the south at unchanged floor,
    without restricting the new queen to the original ray. -/
theorem columnZeroBreach {s J : ℕ} {k : ℤ} {w Q W : P}
    (big : 1≤s) (rows : 0≤k ∧ k≤9) (safe : ¬DefenseLine Q (place s (0,k)))
    (step : WMove (N s) w Q (place s (0,k)) W Q)
    (x : W.1=(s:ℤ)+1) (y : (s:ℤ)+8≤W.2)
    (balance : 0≤pathDebt (center s) W J) :
    ∃ f, BMove (N s) W Q (place s (0,k)) f ∧
      Fence s (south s) ((s:ℤ)+k) 0 ((s:ℤ)-1) J 3 W Q f := by
  have no := (sameQueenKing step).2.2
  have gap : (place s (0,k)).2+2≤W.2 := by
    simp [KAdj,abs_le,tr,Prod.ext_iff,x] at no
    simp [tr]
    omega
  have ed : Edge (N s) ((s:ℤ)-1) (place s (0,k)) := by
    simp [Edge,tr,N]
    omega
  have room : ((s:ℤ)-1)+1≤(place s (0,k)).1 ∧
      (place s (0,k)).1+((s:ℤ)-1)+1<N s ∧
      ((s:ℤ)-1)+1≤(place s (0,k)).2 := by simp [tr,N]; omega
  obtain ⟨f,r,p⟩ := cornerHinge (by omega) ed room safe gap
  refine ⟨f,r,⟨by omega,by omega,?_,?_,by omega⟩⟩
  · simpa [south,coreFrame,Frame4.identity,tr] using p
  · simpa [south,coreFrame,Frame4.identity,tr] using gap

/-- An unchanged west pair wholly on the inner column can retighten
    its wall at no cost. The two kinds of aligned seat together cover
    both columns of the lower10 second-queen rear strip. -/
theorem columnMinusOneBreach {s J : ℕ} {w Q b : P}
    (big : 1≤s)
    (pair : Pair (N s) ((s:ℤ)-1) ((s:ℤ)-1) ((west s).toFun Q) ((west s).toFun b))
    (x : (s:ℤ)+1≤w.1) (balance : 0≤pathDebt (center s) w J) :
    ∃ f, BMove (N s) w Q b f ∧
      Fence s (west s) ((s:ℤ)-1) 0 ((s:ℤ)-1) J 3 w Q f := by
  have gap : ((s:ℤ)-1)+2≤((west s).toFun w).2 := by
    simp [west,Frame4.transpose]
    omega
  obtain ⟨f,move,paired⟩ := walk (by omega) gap pair
  refine ⟨(west s).back f,(west s).reply move,
    ⟨by omega,by omega,by simpa only [(west s).right] using paired,gap,by omega⟩⟩

/-- The first repaid bank uses its two king moves in the positive y
    direction. Any subsequent zero-debt endpoint must continue that
    axis at full speed, even through an arbitrary number of queens. -/
theorem bankTravel {s l J Z : ℕ} {W Q B : P}
    (p : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l J Z W Q B) :
    spread (W0 s) W≤(J:ℤ)-2 := by
  induction p with
  | nil => simp [spread]
  | step _ mv _ _ ih =>
    rcases mv with ⟨rfl,_,adj,_,_⟩|⟨rfl,_⟩
    · have travel := spreadStep (A:=W0 s) adj
      simp [jStep,Ne.symm adj.1]
      omega
    · simpa [jStep] using ih

theorem bankGeodesicNorth {s l J Z : ℕ} {W Q B : P}
    (p : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l J Z W Q B)
    (zero : pathDebt (center s) W J=0) : W.2=(s:ℤ)+(J:ℤ)+4 := by
  have steps := bankTravel p
  simp [spread,max_le_iff,abs_le,tr] at steps
  have hits : (J:ℤ)=max |W.1-((s:ℤ)+4)| |W.2-((s:ℤ)+4)| := by
    simp [pathDebt,spread,center,tr] at zero
    omega
  have small : |W.1-((s:ℤ)+4)| < (J:ℤ) := by rw [abs_lt]; omega
  have mag : |W.2-((s:ℤ)+4)|=(J:ℤ) := by
    have bound : |W.1-((s:ℤ)+4)| ≤ |W.2-((s:ℤ)+4)| := by
      by_contra bad
      have rev : |W.2-((s:ℤ)+4)| ≤ |W.1-((s:ℤ)+4)| := by omega
      rw [max_eq_left rev] at hits
      omega
    exact (max_eq_right bound).symm.trans hits.symm
  by_cases nonneg : 0≤W.2-((s:ℤ)+4)
  · rw [abs_of_nonneg nonneg] at mag
    omega
  · rw [abs_of_nonpos (by omega)] at mag
    omega

#print axioms cornerHinge
#print axioms columnZeroBreach
#print axioms columnMinusOneBreach
#print axioms bankGeodesicNorth
end OMA.S_oeis_a225551.SolLower11
