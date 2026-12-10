module
public import L12Refund
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev DB (s : ℕ) := place s (3,8)

def BaffleSpoiler (q : P) : Prop :=
  q=(1,8) ∨ q=(1,6) ∨ q=(1,10) ∨ q=(3,5) ∨ q=(0,5) ∨
    q=(6,5) ∨ q=(3,7) ∨ q=(4,8) ∨ q=(3,3) ∨ q=(-2,8)

private theorem secondRay {s : ℕ} {p : P}
    (m : WMove (N s) (W0 s) (PQueen s) (DN s) (W0 s) (place s p)) :
    DefenseLine (1,5) p := by
  rcases m with ⟨_,_,a,_⟩|⟨_,_,_,_,r⟩
  · exact (a.1 rfl).elim
  · obtain ⟨d,hd,k,_,eq,_⟩:=r
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [DefenseLine,tr,Prod.ext_iff] at eq ⊢ <;> omega

/-- The earliest queen cut on the east alternative is not left
    unrestricted. A shared denying square covers the entire
    complement of this ten-point intersection of rays. -/
theorem earlyElbowBaffle {s : ℕ} {p : P}
    (m : WMove (N s) (W0 s) (PQueen s) (DN s) (W0 s) (place s p)) :
    BaffleSpoiler p ∨
      BMove (N s) (W0 s) (place s p) (DN s) (DB s) ∧
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) 2 2 3 (W0 s) (place s p) (DB s) := by
  by_cases line : DefenseLine p (3,8)
  · left
    have ray := secondRay m
    have pos (x y : ℤ) (X : p.1=x) (Y : p.2=y) : p=(x,y) := Prod.ext X Y
    simp only [DefenseLine,Prod.fst,Prod.snd] at ray line
    unfold BaffleSpoiler
    rcases ray with a|a|a|a <;> rcases line with b|b|b|b
    · omega
    · exact Or.inl (pos (1) (8) (by omega) (by omega))
    · exact Or.inr (Or.inl (pos (1) (6) (by omega) (by omega)))
    · exact Or.inr (Or.inr (Or.inl (pos (1) (10) (by omega) (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (pos (3) (5) (by omega) (by omega)))))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pos (0) (5) (by omega) (by omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pos (6) (5) (by omega) (by omega)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pos (3) (7) (by omega) (by omega))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pos (4) (8) (by omega) (by omega)))))))))
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pos (3) (3) (by omega) (by omega))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pos (-2) (8) (by omega) (by omega))))))))))
    · omega
    · omega
  · right
    have r : BMove (N s) (W0 s) (place s p) (DN s) (DB s) := replyOffRay
      (by simp [OnBoard,tr,N] <;> omega) (by simp [KAdj,tr,abs_le,Prod.ext_iff] <;> omega)
      (by simp [Apart,tr] <;> omega) (liftOff line)
    have ne : DB s≠place s p := by
      intro e
      have h := placeEq.mp e
      rw [←h] at line
      exact line (Or.inl rfl)
    have trail := PaidLine.step (selectElbow elbowOneFive (s:=s) highOnlyMove).2 m r ne
    exact ⟨r,by simpa [jStep,zStep] using trail⟩

theorem baffleKingPays {s : ℕ} {Q U : P}
    (m : WMove (N s) (W0 s) Q (DB s) U Q) : 1≤pathDebt (center s) U 3 := by
  have a := sameQueenKing m
  have k := a.1
  have far := a.2.2
  simp [KAdj,abs_le,tr] at k
  have low : U.2≤(s:ℤ)+6 := by
    by_contra up
    have y : U.2=(s:ℤ)+7 := by omega
    simp [KAdj,abs_le,Prod.ext_iff,tr,y] at far
    omega
  have dist : spread (center s) U≤2 := by
    simp [spread,tr,max_le_iff,abs_le]
    omega
  unfold pathDebt
  omega

theorem baffleNextKing {s : ℕ} {Q U : P} (big : 1≤s)
    (st : Start (N s) (W0 s) Q (DB s)) (m : WMove (N s) (W0 s) Q (DB s) U Q) :
    ∃ f, BMove (N s) U Q (DB s) f ∧
      (f=Q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun (DB s)).2
        (-1) ((s:ℤ)-1) 3 3 U Q f) := by
  have credit := baffleKingPays m
  have depth : Edge (N s) (s:ℤ) (DB s) := by simp [Edge,N,tr];omega
  apply hinge st m depth (by omega) (by unfold N;omega)
  unfold Bill
  omega

theorem baffleNextQueen {s : ℕ} {q Q : P} (big : 1≤s)
    (st : Start (N s) (W0 s) q (DB s)) (m : WMove (N s) (W0 s) q (DB s) (W0 s) Q) :
    ∃ f, BMove (N s) (W0 s) Q (DB s) f ∧
      (f=Q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a) ((coreFrame (N s) a).toFun (DB s)).2
        (-1) ((s:ℤ)-1) 2 4 (W0 s) Q f) := by
  have depth : Edge (N s) (s:ℤ) (DB s) := by simp [Edge,N,tr];omega
  apply hinge st m depth (by omega) (by unfold N;omega)
  unfold Bill
  rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide]
  omega

#print axioms earlyElbowBaffle
#print axioms baffleKingPays
#print axioms baffleNextKing
#print axioms baffleNextQueen
end OMA.S_oeis_a225551.SolLower12
