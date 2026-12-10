module
public import L10Short
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "geop" : tactic =>
  `(tactic| (simp [west,north,south,Frame4.transpose,Frame4.mirror,Frame4.chain,Frame4.identity,
    coreFrame,DeepArrival.FileMirror.rot,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff]
    <;> omega))

abbrev PQueen (s : ℕ) := place s (1,5)
abbrev PSplit (s : ℕ) := place s (1,9)
abbrev PLow (s : ℕ) := place s (0,7)
abbrev PHigh (s : ℕ) := place s (0,8)

/-- The old depth-s pair cannot be carried around the late corner.
    These are exactly the actual replies, with no edge fiction. -/
theorem paidBreachReplies {s : ℕ} (big : 1≤s) (f : Pt) :
    BMove (N s) (PSplit s) (PQueen s) (PLow s) f ↔
      f=place s (-1,6) ∨ f=place s (-1,8) := by
  change BMove (N s) (tile (s,s) (1,9)) (tile (s,s) (1,5)) (tile (s,s) (0,7)) f ↔ _
  rw [realTileReplies]
  constructor
  · rintro ⟨u,mem,rfl,_⟩
    have shape : (localReplies (1,9) (1,5) (0,7)).all
        (fun a => decide (a=(-1,6) ∨ a=(-1,8)))=true := by decide
    simp only [List.all_eq_true,decide_eq_true_eq] at shape
    rcases shape u mem with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨(-1,6),by decide,rfl,by geop⟩
    · exact ⟨(-1,8),by decide,rfl,by geop⟩

theorem paidBreachExactDepth {s : ℕ} (big : 1≤s) {f : Pt}
    (r : BMove (N s) (PSplit s) (PQueen s) (PLow s) f) :
    trueDepth (N s) f=(s:ℤ)-1 := by
  rcases (paidBreachReplies big f).mp r with rfl|rfl
  · rw [translatedDepth,show trueDepth 9 (-1,6) = -1 by decide]; omega
  · rw [translatedDepth,show trueDepth 9 (-1,8) = -1 by decide]; omega

/-- For this fixed-Q short pair the low seat follows an odd number t
    of king moves. Even an arbitrary delay cannot reach [1,9] from
    the bank at t+1<4. The forced depth loss is a real clock payment. -/
theorem paidBreachRepair {s t : ℕ} (big : 1≤s) (parity : t%2=1)
    (envelope : (9:ℤ)≤6+(t:ℤ)+1) :
    BMove (N s) (PSplit s) (PQueen s) (PLow s) (place s (-1,6)) ∧
      Fence s (south s) ((s:ℤ)+7) 0 ((s:ℤ)-1) (t+3) 2
        (PSplit s) (PQueen s) (place s (-1,6)) := by
  refine ⟨(paidBreachReplies big _).mpr (Or.inl rfl),
      ⟨by omega,by omega,⟨(south s).toFun (PLow s),by geop⟩,by geop,?_⟩⟩
  rw [shiftedDebt]
  unfold pathDebt
  rw [show spread (4,4) (1,9)=5 by decide]
  omega

/-- A fully actual witness from the repaid bank, on every odd board
    where [1,9] is physical. The lower reserve nevertheless stays
    within the same C=0 on this branch. -/
theorem paidBreachLine {s : ℕ} (big : 1≤s) :
    PaidLine s 0 0 (center s) (checkQ s) (tr s 4 6) 8 6 2
      (PSplit s) (PQueen s) (place s (-1,6)) := by
  have qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (PQueen s) := by
    refine Or.inr ⟨rfl,by geop,by geop,by geop,(-1,0),by decide,3,by decide,by geop,?_⟩
    intro j lo hi
    rintro (eq|eq) <;> simp [tr,Prod.ext_iff] at eq <;> omega
  have bm : BMove (N s) (W0 s) (PQueen s) (B0 s) (PHigh s) :=
    (shortMount (s:=s) (p:=(1,5)) (k:=7) (by simp [ShortRow]) (by simp [DefenseLine]) (by simp [DefenseLine])).1
  have m1 : WMove (N s) (W0 s) (PQueen s) (PHigh s) (place s (3,7)) (PQueen s) :=
    Or.inl ⟨rfl,by geop,by geop,by geop,by geop,by geop⟩
  have m2 : WMove (N s) (place s (3,7)) (PQueen s) (PLow s) (place s (3,8)) (PQueen s) :=
    Or.inl ⟨rfl,by geop,by geop,by geop,by geop,by geop⟩
  have m3 : WMove (N s) (place s (3,8)) (PQueen s) (PHigh s) (place s (2,9)) (PQueen s) :=
    Or.inl ⟨rfl,by geop,by geop,by geop,by geop,by geop⟩
  have m4 : WMove (N s) (place s (2,9)) (PQueen s) (PLow s) (PSplit s) (PQueen s) :=
    Or.inl ⟨rfl,by geop,by geop,by geop,by geop,by geop⟩
  have b1 : BMove (N s) (place s (3,7)) (PQueen s) (PHigh s) (PLow s) :=
    replyOffRay (by geop) (by geop) (by geop) (by geop)
  have b2 : BMove (N s) (place s (3,8)) (PQueen s) (PLow s) (PHigh s) :=
    replyOffRay (by geop) (by geop) (by geop) (by geop)
  have b3 : BMove (N s) (place s (2,9)) (PQueen s) (PHigh s) (PLow s) :=
    replyOffRay (by geop) (by geop) (by geop) (by geop)
  have b4 := (paidBreachRepair (s:=s) (t:=3) big (by decide) (by decide)).1
  have p0 := PaidLine.step (bankActual s) qm bm (by geop)
  have p1 := PaidLine.step p0 m1 b1 (by geop)
  have p2 := PaidLine.step p1 m2 b2 (by geop)
  have p3 := PaidLine.step p2 m3 b3 (by geop)
  have p4 := PaidLine.step p3 m4 b4 (by geop)
  simpa [jStep,zStep,placeEq] using p4

#print axioms paidBreachReplies
#print axioms paidBreachExactDepth
#print axioms paidBreachRepair
#print axioms paidBreachLine
end OMA.S_oeis_a225551.SolLower10
