module
public import L10Cross
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def south (s : ℕ) : Frame4 (N s) := coreFrame (N s) .north

local macro "geoh" : tactic =>
  `(tactic| (simp [west,north,south,Frame4.transpose,Frame4.mirror,Frame4.chain,Frame4.identity,coreFrame,
    DeepArrival.FileMirror.rot,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- King-only delay at the first west bank. The lower y-envelope
    remembers the actual number of king moves, even if the two seats
    cycle for arbitrarily many turns. -/
def Hold (s t : ℕ) (w b : Pt) : Prop :=
  (s:ℤ)+3≤w.1 ∧ (s:ℤ)+6-(t:ℤ)≤w.2 ∧
    (b=place s (1,6) ∨ b=place s (1,7)) ∧ 0≤pathDebt (center s) w (t+2)

theorem holdEntry (s : ℕ) : Hold s 0 (W0 s) (B0 s) := by
  refine ⟨by simp [tr],by simp [tr],Or.inr rfl,?_⟩
  change 0≤pathDebt (center s) (W0 s) 2
  rw [shiftedDebt]
  decide

private theorem debtNorth {s t : ℕ} {U : Pt}
    (x : U.1=(s:ℤ)+2) (lo : (s:ℤ)+6-((t:ℤ)+1)≤U.2) (hi : U.2≤(s:ℤ)+5) :
    1≤pathDebt (center s) U (t+3) := by
  have bound : spread (center s) U ≤ (t:ℤ)+2 := by
    simp only [spread,center,tr,Prod.fst,Prod.snd]
    exact max_le (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  unfold pathDebt
  omega

private theorem debtForward {s t : ℕ} {w U : Pt}
    (prev : 0≤pathDebt (center s) w (t+2))
    (step : KAdj w U) : 0≤pathDebt (center s) U (t+3) := by
  have h := spreadStep (A:=center s) step
  unfold pathDebt at *
  omega

/-- On every legal king move, either swap seats or cross into a named
    north/south fence, with no increase in net deficit. Unlike a
    two-move case split, this includes a delayed first king exit. -/
theorem holdOrTurn {s t : ℕ} {w b U : Pt}
    (p : Hold s t w b)
    (move : WMove (N s) w (Q0 s) b U (Q0 s)) :
    ∃ f, BMove (N s) U (Q0 s) b f ∧
      (Hold s (t+1) U f ∨
       Fence s (north s) ((s:ℤ)+2) 0 ((s:ℤ)+1) (t+3) 1 U (Q0 s) f ∨
       Fence s (north s) (s:ℤ) 0 (s:ℤ) (t+3) 1 U (Q0 s) f ∨
       Fence s (south s) ((s:ℤ)+6) 0 ((s:ℤ)+1) (t+3) 1 U (Q0 s) f ∨
       Fence s (south s) ((s:ℤ)+7) 0 ((s:ℤ)+1) (t+3) 1 U (Q0 s) f) := by
  obtain ⟨xw,yw,bs,credit⟩ := p
  obtain ⟨adj,_,far⟩ := sameQueenKing move
  have close := adj.2
  simp only [abs_le] at close
  have lower : (s:ℤ)+6-((t:ℤ)+1)≤U.2 := by omega
  have balance := debtForward credit adj
  by_cases stay : (s:ℤ)+3≤U.1
  · rcases bs with rfl|rfl
    · refine ⟨place s (1,7),replyOffRay (by geoh) (by geoh) (by geoh) (by geoh),Or.inl ?_⟩
      exact ⟨stay,by push_cast; exact lower,Or.inr rfl,by simpa [Nat.add_assoc] using balance⟩
    · refine ⟨place s (1,6),replyOffRay (by geoh) (by geoh) (by geoh) (by geoh),Or.inl ?_⟩
      exact ⟨stay,by push_cast; exact lower,Or.inl rfl,by simpa [Nat.add_assoc] using balance⟩
  · have cross : U.1=(s:ℤ)+2 := by omega
    rcases bs with rfl|rfl
    · have side : U.2≤(s:ℤ)+4 ∨ (s:ℤ)+8≤U.2 := by
        simp [KAdj,tr,abs_le,Prod.ext_iff,cross] at far
        omega
      rcases side with lo|hi
      · refine ⟨place s (1,7),replyOffRay (by geoh) (by geoh) (by geoh) (by geoh),Or.inr (Or.inl ?_)⟩
        exact ⟨by omega,by omega,⟨(north s).toFun (place s (1,6)),by geoh⟩,by geoh,by omega⟩
      · refine ⟨place s (2,6),replyOffRay (by geoh) (by geoh) (by geoh) (by geoh),
          Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
        exact ⟨by omega,by omega,⟨(south s).toFun (place s (1,6)),by geoh⟩,by geoh,by omega⟩
    · have side : U.2≤(s:ℤ)+5 ∨ (s:ℤ)+9≤U.2 := by
        simp [KAdj,tr,abs_le,Prod.ext_iff,cross] at far
        omega
      rcases side with lo|hi
      · have owes := debtNorth cross lower lo
        refine ⟨BN s,replyOffRay (by geoh) (by geoh) (by geoh) (by geoh),Or.inr (Or.inr (Or.inl ?_))⟩
        exact ⟨by omega,by omega,⟨(north s).toFun (BN' s),by geoh⟩,by geoh,by omega⟩
      · refine ⟨place s (1,6),replyOffRay (by geoh) (by geoh) (by geoh) (by geoh),
          Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        exact ⟨by omega,by omega,⟨(south s).toFun (place s (1,7)),by geoh⟩,by geoh,by omega⟩

#print axioms holdEntry
#print axioms holdOrTurn
end OMA.S_oeis_a225551.SolLower10
