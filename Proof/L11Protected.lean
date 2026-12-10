module
public import L11Repair
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local macro "geo" : tactic =>
  `(tactic| (simp [tr,N,OnBoard,Edge,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))
local macro "king" : tactic =>
  `(tactic| exact Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩)

abbrev CQ (s : ℕ) := place s (1,7)
abbrev CL (s : ℕ) := place s (-1,8)
abbrev CH (s : ℕ) := place s (0,9)

private theorem spendCert {s J : ℕ} {w b : P}
    (depth : trueDepth 9 b=(-2:ℤ)) (p : pathDebt (4,4) w J=0) :
    unpaid s J 3 (place s w) (place s b)=1 := by
  unfold unpaid
  rw [translatedDepth,depth,shiftedDebt,p]
  omega

theorem protectedParent {s : ℕ} (big : 2≤s) :
    PaidLine s 0 0 (center s) (checkQ s) (tr s 4 6) 6 4 2
      (C2W s) (PQueen s) (PHigh s) := by
  have qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (PQueen s) := by
    refine Or.inr ⟨rfl,by geo,by geo,by geo,(-1,0),by decide,3,by decide,by geo,?_⟩
    intro j lo hi
    rintro (e|e) <;> simp [tr,Prod.ext_iff] at e <;> omega
  have n0 := (shortMount (s:=s) (p:=(1,5)) (k:=7)
    (by simp [ShortRow]) (by unfold DefenseLine; decide) (by unfold DefenseLine; decide)).1
  have m1 : WMove (N s) (W0 s) (PQueen s) (PHigh s) (place s (3,7)) (PQueen s) := by king
  have b1 : BMove (N s) (place s (3,7)) (PQueen s) (PHigh s) (PLow s) :=
    replyOffRay (by geo) (by geo) (by geo) (by geo)
  have m2 : WMove (N s) (place s (3,7)) (PQueen s) (PLow s) (C2W s) (PQueen s) := by king
  have b2 : BMove (N s) (C2W s) (PQueen s) (PLow s) (PHigh s) :=
    replyOffRay (by geo) (by geo) (by geo) (by geo)
  have p0 := PaidLine.step (bankActual s) qm n0 (by geo)
  have p1 := PaidLine.step p0 m1 b1 (by geo)
  have p2 := PaidLine.step p1 m2 b2 (by geo)
  simpa [jStep,zStep,placeEq] using p2

theorem protectedQueen {s : ℕ} (big : 2≤s) :
    WMove (N s) (C2W s) (PQueen s) (PHigh s) (C2W s) (CQ s) := by
  refine Or.inr ⟨rfl,by geo,by geo,by geo,(0,1),by decide,2,by decide,by geo,?_⟩
  intro j lo hi
  rintro (e|e) <;> simp [tr,Prod.ext_iff] at e <;> omega

theorem protectedReplies {s : ℕ} (big : 2≤s) (f : P) :
    BMove (N s) (C2W s) (CQ s) (PHigh s) f ↔ f=CL s ∨ f=CH s := by
  change BMove (N s) (tile (s,s) (2,8)) (tile (s,s) (1,7)) (tile (s,s) (0,8)) f ↔ _
  rw [realTileReplies]
  constructor
  · rintro ⟨u,mem,rfl,_⟩
    have cert : (localReplies (2,8) (1,7) (0,8)).all
        (fun a => decide (a=(-1,8) ∨ a=(0,9)))=true := by decide
    simp only [List.all_eq_true,decide_eq_true_eq] at cert
    rcases cert u mem with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨(-1,8),by decide,rfl,by geo⟩
    · exact ⟨(0,9),by decide,rfl,by geo⟩

theorem protectedLow {s : ℕ} (big : 2≤s) :
    WMove (N s) (C2W s) (CQ s) (CL s) (C2U s) (CQ s) ∧
      ∀ f, BMove (N s) (C2U s) (CQ s) (CL s) f → unpaid s 5 3 (C2U s) f=1 := by
  refine ⟨by king,?_⟩
  intro f r
  change BMove (N s) (tile (s,s) (1,9)) (tile (s,s) (1,7)) (tile (s,s) (-1,8)) f at r
  obtain ⟨u,mem,rfl,_⟩:=realTileReplies.mp r
  have cert : (localReplies (1,9) (1,7) (-1,8)).all
      (fun a => decide (trueDepth 9 a = -2))=true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact spendCert (cert u mem) (by decide)

theorem protectedHighWait {s : ℕ} (big : 2≤s) :
    WMove (N s) (C2W s) (CQ s) (CH s) (place s (2,9)) (CQ s) ∧
      ∀ f, BMove (N s) (place s (2,9)) (CQ s) (CH s) f →
        f=CL s ∨ unpaid s 5 3 (place s (2,9)) f=1 := by
  refine ⟨by king,?_⟩
  intro f r
  change BMove (N s) (tile (s,s) (2,9)) (tile (s,s) (1,7)) (tile (s,s) (0,9)) f at r
  obtain ⟨u,mem,rfl,_⟩ := realTileReplies.mp r
  have cert : (localReplies (2,9) (1,7) (0,9)).all
      (fun a => decide (a=(-1,8) ∨ trueDepth 9 a = -2))=true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  rcases cert u mem with rfl|er
  · exact Or.inl rfl
  · exact Or.inr (spendCert er (by decide))

theorem protectedDelayed {s : ℕ} (big : 2≤s) :
    WMove (N s) (place s (2,9)) (CQ s) (CL s) (place s (1,10)) (CQ s) ∧
      ∀ f, BMove (N s) (place s (1,10)) (CQ s) (CL s) f →
        unpaid s 6 3 (place s (1,10)) f=1 := by
  refine ⟨by king,?_⟩
  intro f r
  change BMove (N s) (tile (s,s) (1,10)) (tile (s,s) (1,7)) (tile (s,s) (-1,8)) f at r
  obtain ⟨u,mem,rfl,_⟩:=realTileReplies.mp r
  have cert : (localReplies (1,10) (1,7) (-1,8)).all
      (fun a => decide (trueDepth 9 a = -2))=true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact spendCert (cert u mem) (by decide)

#print axioms protectedParent
#print axioms protectedQueen
#print axioms protectedReplies
#print axioms protectedLow
#print axioms protectedHighWait
#print axioms protectedDelayed
end OMA.S_oeis_a225551.SolLower11
