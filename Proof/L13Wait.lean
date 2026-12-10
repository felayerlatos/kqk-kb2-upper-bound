module
public import L13Canopy
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower13
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem whiteNotQueen {n : ℕ} {w q b U : P}
    (m : WMove n w q b U q) : U≠q := by
  rcases m with ⟨_,_,_,x,_,_⟩|⟨rfl,_,x,_⟩
  · exact x
  · exact Ne.symm x

/-- A horizontal waiting pair. The queen itself rules out the
    middle geodesic landing on the FIRST king, so a single move
    at each seat works for all White options until y=10. -/
theorem horizontalWait {s : ℕ} :
    BMove (N s) (W0 s) (place s (3,7)) (DN s) (place s (1,8)) ∧
    Walkway s 4 2 (W0 s) (place s (3,7)) (place s (1,8)) := by
  let p : P := (3,7)
  let a : P := (1,8)
  let b : P := (0,8)
  change BMove (N s) (W0 s) (place s p) (DN s) (place s a) ∧
    Walkway s 4 2 (W0 s) (place s p) (place s a)
  have aD : Inner 0 a := by unfold a Inner;decide
  have bD : Inner 0 b := by unfold b Inner;decide
  have aO : ¬DefenseLine p a := by unfold p a DefenseLine;decide
  have bO : ¬DefenseLine p b := by unfold p b DefenseLine;decide
  have ab : KAdj a b := by unfold a b KAdj;decide
  have ba : KAdj b a := by unfold a b KAdj;decide
  refine ⟨replyRelative (by omega) aD (by unfold a KAdj;decide) ?_ aO,?_⟩
  · simp [a,Apart,tr] <;> omega
  · right
    refine ⟨bankPace s,liveDepth (by omega) aD,freeNotQueen aO,?_⟩
    intro U move pU
    have xlo := pU.1
    have yU : U.2=(s:ℤ)+7 := by have y0 := pU.2.2; omega
    have ap := kingApart move
    have ni := whiteNotQueen move
    simp [a,Apart,tr,yU] at ap
    simp [p,tr,Prod.ext_iff,yU] at ni
    have xU : (s:ℤ)+4≤U.1 := by omega
    refine ⟨place s b,replyRelative (by omega) bD ab (by simp [b,Apart,tr];omega) bO,
      Or.inr (Or.inr ?_)⟩
    refine ⟨pU,liveDepth (by omega) bD,freeNotQueen bO,?_⟩
    intro V mV pV
    have mv := (sameQueenKing mV).1
    simp [KAdj,abs_le] at mv
    have xV : (s:ℤ)+3≤V.1 := by omega
    refine ⟨place s a,replyRelative (by omega) aD ba (by simp [a,Apart,tr];omega) aO,
      Or.inr (Or.inr ?_)⟩
    refine ⟨pV,liveDepth (by omega) aD,freeNotQueen aO,?_⟩
    intro W mw pw
    have yW : W.2=(s:ℤ)+9 := by have y0 := pw.2.2; omega
    have near := (sameQueenKing mw).1
    simp [KAdj,abs_le] at near
    have sep := kingApart mw
    simp [a,Apart,tr,yW] at sep
    have xW : (s:ℤ)+3≤W.1 := by omega
    refine ⟨place s b,replyRelative (by omega) bD ab (by simp [b,Apart,tr];omega) bO,
      Or.inr (Or.inr ?_)⟩
    refine ⟨pw,liveDepth (by omega) bD,freeNotQueen bO,?_⟩
    intro X _ pX
    have yX : X.2=(s:ℤ)+10 := by have y0 := pX.2.2; omega
    refine ⟨place s a,replyRelative (by omega) aD ba (by simp [a,Apart,tr,yX] <;> omega) aO,
      Or.inr (walkwayRear ?_)⟩
    exact relativeRear (H:=8) pX (by omega) (by omega) (by omega)
      aD bD (by unfold a;decide) (by unfold b;decide) (by omega) ab aO bO

private theorem liftFork {s : ℕ} {p : P} (big : 1≤s)
    (h : BaffleSpoiler p) :
    ∃ f, BMove (N s) (W0 s) (place s p) (DN s) f ∧
      (f=place s p ∨ Walkway s 4 2 (W0 s) (place s p) f) := by
  unfold BaffleSpoiler at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨place s (1,8),⟨?_,?_,?_,?_,Or.inl rfl⟩,Or.inl rfl⟩ <;>
      simp [OnBoard,KAdj,abs_le,N,tr,Prod.ext_iff] <;> omega
  · exact ⟨_,(twoCanopies big (Or.inl rfl)).1,Or.inr (twoCanopies big (Or.inl rfl)).2⟩
  · exact ⟨_,(twoCanopies big (Or.inr rfl)).1,Or.inr (twoCanopies big (Or.inr rfl)).2⟩
  · obtain ⟨f,r,g⟩ := sixStairs (s:=s) (Or.inl rfl)
    exact ⟨f,r,Or.inr g⟩
  · obtain ⟨f,r,g⟩ := sixStairs (s:=s) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    exact ⟨f,r,Or.inr g⟩
  · obtain ⟨f,r,g⟩ := sixStairs (s:=s) (Or.inr (Or.inl rfl))
    exact ⟨f,r,Or.inr g⟩
  · exact ⟨_,(horizontalWait (s:=s)).1,Or.inr (horizontalWait (s:=s)).2⟩
  · obtain ⟨f,r,g⟩ := sixStairs (s:=s) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    exact ⟨f,r,Or.inr g⟩
  · obtain ⟨f,r,g⟩ := sixStairs (s:=s) (Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨f,r,Or.inr g⟩
  · obtain ⟨f,r,g⟩ := sixStairs (s:=s) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    exact ⟨f,r,Or.inr g⟩

theorem eastTen {s : ℕ} {p : P} (big : 1≤s)
    (h : BaffleSpoiler p)
    (qm : WMove (N s) (W0 s) (PQueen s) (DN s) (W0 s) (place s p)) :
    ∃ f, BMove (N s) (W0 s) (place s p) (DN s) f ∧
      (f=place s p ∨ Walkway s 4 2 (W0 s) (place s p) f ∧
        PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 2 2 3 (W0 s) (place s p) f) := by
  obtain ⟨f,r,cap|g⟩ := liftFork (s:=s) big h
  · exact ⟨f,r,Or.inl cap⟩
  · by_cases cap : f=place s p
    · exact ⟨f,r,Or.inl cap⟩
    · have trail := PaidLine.step (selectElbow elbowOneFive (s:=s) highOnlyMove).2 qm r cap
      exact ⟨f,r,Or.inr ⟨g,by simpa [jStep,zStep] using trail⟩⟩

/-- The old baffle remains a distinguished output, so its stronger
    cap is not lost by forcing it through the bridge used for the ten. -/
theorem eastEveryEarliestQueen {s : ℕ} {p : P} (big : 1≤s)
    (m : WMove (N s) (W0 s) (PQueen s) (DN s) (W0 s) (place s p)) :
    ∃ f, BMove (N s) (W0 s) (place s p) (DN s) f ∧
      (f=place s p ∨
        PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 2 2 3 (W0 s) (place s p) f ∧
          (f=DB s ∨ Walkway s 4 2 (W0 s) (place s p) f)) := by
  rcases earlyElbowBaffle m with h|⟨r,line⟩
  · obtain ⟨f,r,cap|⟨g,line⟩⟩ := eastTen big h m
    · exact ⟨f,r,Or.inl cap⟩
    · exact ⟨f,r,Or.inr ⟨line,Or.inr g⟩⟩
  · exact ⟨DB s,r,Or.inr ⟨line,Or.inl rfl⟩⟩

#print axioms horizontalWait
#print axioms eastTen
#print axioms eastEveryEarliestQueen
end OMA.S_oeis_a225551.SolLower13
