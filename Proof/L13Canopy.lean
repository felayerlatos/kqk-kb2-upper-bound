module
public import L13Stairs
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower13
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- The upper canopy first shifts its column, holds y=9 once,
    and drops on the same column when the king reaches y=8. -/
def Canopy (p a : P) (c : ℤ) : Prop :=
  (c=2 ∨ c=4) ∧ Inner 1 a ∧ a.2≤7 ∧ KAdj (3,7) a ∧
    ¬DefenseLine p (3,9) ∧ ¬DefenseLine p (c,9) ∧
    ¬DefenseLine p (c,8) ∧ ¬DefenseLine p (3,7) ∧ ¬DefenseLine p a

theorem canopyWalk {s : ℕ} {p a : P} {c : ℤ} (big : 1≤s) (h : Canopy p a c) :
    BMove (N s) (W0 s) (place s p) (DN s) (place s (3,9)) ∧
      Walkway s 4 2 (W0 s) (place s p) (place s (3,9)) := by
  obtain ⟨cX,aD,aY,ka,fO,gO,hO,iO,aO⟩ := h
  have fD : Inner (-1) (3,9) := by unfold Inner;decide
  have gD : Inner (-1) (c,9) := by rcases cX with rfl|rfl <;> unfold Inner <;> decide
  have hD : Inner 0 (c,8) := by rcases cX with rfl|rfl <;> unfold Inner <;> decide
  have iD : Inner 1 (3,7) := by unfold Inner;decide
  have kg : KAdj (3,9) (c,9) := by rcases cX with rfl|rfl <;> unfold KAdj <;> decide
  have kh : KAdj (c,9) (c,8) := by rcases cX with rfl|rfl <;> unfold KAdj <;> decide
  have ki : KAdj (c,8) (3,7) := by rcases cX with rfl|rfl <;> unfold KAdj <;> decide
  refine ⟨replyRelative (by omega) fD (by unfold KAdj;decide) ?_ fO,?_⟩
  · simp [Apart,tr] <;> omega
  · right
    refine ⟨bankPace s,liveDepth (by omega) fD,freeNotQueen fO,?_⟩
    intro U _ pU
    have yU : U.2=(s:ℤ)+7 := by have y0 := pU.2.2; omega
    refine ⟨place s (c,9),replyRelative (by omega) gD kg ?_ gO,Or.inr (Or.inr ?_)⟩
    · simp [Apart,tr,yU] <;> omega
    · refine ⟨pU,liveDepth (by omega) gD,freeNotQueen gO,?_⟩
      intro V mv pV
      have yV : V.2=(s:ℤ)+8 := by have y0 := pV.2.2; omega
      have cross := kingApart mv
      simp [Apart,tr,yV] at cross
      refine ⟨place s (c,8),replyRelative (by omega) hD kh ?_ hO,Or.inr (Or.inr ?_)⟩
      · simp [Apart,tr,yV]
        omega
      · refine ⟨pV,liveDepth (by omega) hD,freeNotQueen hO,?_⟩
        intro W _ pW
        have yW : W.2=(s:ℤ)+9 := by have y0 := pW.2.2; omega
        refine ⟨place s (3,7),replyRelative (by omega) iD ki ?_ iO,Or.inr (walkwayRear ?_)⟩
        · simp [Apart,tr,yW] <;> omega
        · exact relativeRear (H:=7) pW (by omega) (by omega) (by omega)
            iD aD (by decide) aY (by omega) ka iO aO

theorem twoCanopies {s : ℕ} {p : P} (big : 1≤s) (h : p=(1,6) ∨ p=(1,10)) :
    BMove (N s) (W0 s) (place s p) (DN s) (place s (3,9)) ∧
      Walkway s 4 2 (W0 s) (place s p) (place s (3,9)) := by
  rcases h with rfl|rfl
  · exact canopyWalk (c:=2) (a:=(4,7)) big (by unfold Canopy Inner KAdj DefenseLine;decide)
  · exact canopyWalk (c:=4) (a:=(2,6)) big (by unfold Canopy Inner KAdj DefenseLine;decide)

/-- The first decrement on either high launch belongs to the
    second queen: every black neighbour actually available has
    exactly this depth. We do not purport to preserve depth s here. -/
theorem upperPaysQueen {s : ℕ} {p f : P} (h : p=(1,6) ∨ p=(1,10))
    (r : BMove (N s) (W0 s) (place s p) (DN s) f) :
    trueDepth (N s) f=(s:ℤ)-1 := by
  have cert : (localReplies (3,6) p (2,8)).all
      (fun a => decide (trueDepth 9 a=(-1:ℤ)))=true := by rcases h with rfl|rfl <;> decide
  change BMove (N s) (tile (s,s) (3,6)) (tile (s,s) p) (tile (s,s) (2,8)) f at r
  obtain ⟨a,mem,rfl,_⟩ := realTileReplies.mp r
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  change trueDepth (N s) (place s a)=(s:ℤ)-1
  rw [translatedDepth,cert a mem]
  omega

#print axioms twoCanopies
#print axioms canopyWalk
#print axioms upperPaysQueen
end OMA.S_oeis_a225551.SolLower13
