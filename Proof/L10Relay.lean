module
public import L10Cycle
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9

local macro "geor" : tactic =>
  `(tactic| (simp [west,Frame4.transpose,tr,N,Free,Edge,OnBoard,DefenseLine,
    Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- The mirror-side loss at the upper seat is real as well, not an
    artefact of avoiding unobstructed queen rays. -/
theorem upperPaidExactDepth {s : ℕ} {f : Pt}
    (r : BMove (N s) (place s (1,6)) (place s (5,4)) (PHigh s) f) :
    trueDepth (N s) f=(s:ℤ)-1 := by
  change BMove (N s) (tile (s,s) (1,6)) (tile (s,s) (5,4)) (tile (s,s) (0,8)) f at r
  obtain ⟨u,mem,rfl,_⟩:=realTileReplies.mp r
  have listed : (localReplies (1,6) (5,4) (0,8)).all
      (fun a => decide (trueDepth 9 a = -1))=true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at listed
  change trueDepth (N s) (place s u)=(s:ℤ)-1
  rw [translatedDepth,listed u mem]
  omega

/-- The first inward crossing of the re-mounted south gate can use a
    clean west pair: the actual shorter distance to A pays for the
    turn and leaves a spare unit. For s=1 the south mount is already
    settled, so a nonexistent [-2,6] is never used. -/
theorem reversePaidSouth {s t : ℕ} {V : Pt} (big : 2≤s) (wait : 3≤t)
    (m : WMove (N s) (PSplit s) (PQueen s) (place s (-1,6)) V (PQueen s))
    (out : V.2<(s:ℤ)+9) :
    BMove (N s) V (PQueen s) (place s (-1,6)) (place s (-2,6)) ∧
    Fence s (west s) ((s:ℤ)-2) (-1) ((s:ℤ)-2) (t+4) 2 V (PQueen s) (place s (-2,6)) := by
  have adj := (sameQueenKing m).1
  have pos : (s:ℤ)≤V.1 ∧ V.1≤(s:ℤ)+2 ∧ V.2=(s:ℤ)+8 := by
    simp [KAdj,abs_le] at adj
    omega
  have dis : spread (center s) V=4 := by
    simp only [spread,pos.2.2]
    have a : |V.1-((s:ℤ)+4)|≤4 := by rw [abs_le]; omega
    have b : |((s:ℤ)+8)-((s:ℤ)+4)|=4 := by
      rw [show ((s:ℤ)+8)-((s:ℤ)+4)=4 by omega]
      decide
    rw [b,max_eq_right a]
  refine ⟨replyOffRay (by geor) (by geor) (by geor) (by geor),
    ⟨by omega,by omega,⟨(west s).toFun (place s (-2,7)),by geor⟩,by geor,?_⟩⟩
  unfold pathDebt
  rw [dis]
  omega

private theorem shortCycleFence {s t : ℕ} {k : ℤ} {p w b : Pt}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (cycle : ShortCycle s t k w b) :
    Fence s (west s) (s:ℤ) 0 (s:ℤ) (t+2) 2 w (place s p) b := by
  unfold ShortRow at rows
  obtain ⟨sep,_,_,credit,seat⟩:=cycle
  by_cases even : t%2=0
  · simp [even] at seat
    subst b
    exact ⟨by omega,by omega,⟨(west s).toFun (place s (0,k)),
      by geor,by geor,westOff hi,by geor,by geor,by geor,westOff lo⟩,by geor,by omega⟩
  · simp [even] at seat
    subst b
    exact ⟨by omega,by omega,⟨(west s).toFun (place s (0,k+1)),
      by geor,by geor,westOff lo,by geor,by geor,by geor,westOff hi⟩,by geor,by omega⟩

/-- The other kind of move in the short phase is fully quantified too.
    A queen replacement resets the pair at one-layer cost, and does
    not guarantee that the former short-seat rules still apply. -/
theorem shortCycleRequeen {s t : ℕ} {k : ℤ} {p w b Q : Pt}
    (big : 1≤s) (rows : ShortRow k)
    (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (cycle : ShortCycle s t k w b) (st : Start (N s) w (place s p) b)
    (m : WMove (N s) w (place s p) b w Q) :
    ∃ f, BMove (N s) w Q b f ∧
      (f=Q ∨ Fence s (west s) (s:ℤ) 0 ((s:ℤ)-1) (t+2) 3 w Q f) := by
  have g := shortCycleFence rows lo hi cycle
  simpa [jStep,zStep] using fenceStep g (by omega) st m g.sep

/-- On the 11-board the one-layer late payment already settles the
    remaining ledger. Neither the axis nor a later queen need be fixed. -/
theorem paidElevenSettled {l J Z : ℕ} {W Q B : Pt}
    (suffix : PaidLine 1 6 2 (PSplit 1) (PQueen 1) (place 1 (-1,6)) l J Z W Q B)
    (on : OnBoard (N 1) B) : unpaid 1 J Z W B≤0 := by
  have g := (paidBreachRepair (s:=1) (t:=3) (by decide) (by decide) (by decide)).2
  change Fence 1 (south 1) 8 0 0 6 2 (PSplit 1) (PQueen 1) (place 1 (-1,6)) at g
  exact settledLine g suffix on

#print axioms shortCycleRequeen
#print axioms paidElevenSettled
#print axioms upperPaidExactDepth
#print axioms reversePaidSouth
end OMA.S_oeis_a225551.SolLower10
