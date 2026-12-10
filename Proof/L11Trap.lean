module
public import L11Hinge
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local macro "geo" : tactic =>
  `(tactic| (simp [west,north,south,Frame4.transpose,Frame4.mirror,Frame4.chain,Frame4.identity,
    coreFrame,DeepArrival.FileMirror.rot,tr,N,OnBoard,Edge,DefenseLine,SolLower10.Free,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

local macro "king" : tactic =>
  `(tactic| exact Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩)

abbrev C2W (s : ℕ) := place s (2,8)
abbrev C2Q (s : ℕ) := place s (-2,7)
abbrev C2B (s : ℕ) := place s (-1,9)
abbrev C2U (s : ℕ) := place s (1,9)
abbrev C2F (s : ℕ) := place s (-1,10)

private theorem queenOne {s : ℕ} :
    WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s (4,1)) := by
  refine Or.inr ⟨rfl,by geo,by geo,by geo,(0,-1),by decide,4,by decide,by geo,?_⟩
  intro j lo hi
  rintro (e|e) <;> simp [tr,Prod.ext_iff] at e <;> omega

theorem queenTwo {s : ℕ} (big : 2≤s) :
    WMove (N s) (C2W s) (place s (4,1)) (PHigh s) (C2W s) (C2Q s) := by
  refine Or.inr ⟨rfl,by geo,by geo,by geo,(-1,1),by decide,6,by decide,by geo,?_⟩
  intro j lo hi
  rintro (e|e) <;> simp [tr,Prod.ext_iff] at e <;> omega

/-- There is no hidden alternative after Q[-2,7] from the named
    high seat. This holds on every physically relevant odd board. -/
theorem afterQueenTwo {s : ℕ} (big : 2≤s) (f : P) :
    BMove (N s) (C2W s) (C2Q s) (PHigh s) f ↔ f=C2B s := by
  change BMove (N s) (tile (s,s) (2,8)) (tile (s,s) (-2,7)) (tile (s,s) (0,8)) f ↔ _
  rw [realTileReplies,show localReplies (2,8) (-2,7) (0,8)=[(-1,9)] by decide]
  constructor
  · rintro ⟨a,mem,rfl,_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst a
    rfl
  · rintro rfl
    exact ⟨(-1,9),by decide,rfl,by geo⟩

theorem queenTwoFence {s : ℕ} (big : 2≤s) :
    Fence s (west s) (s:ℤ) 0 ((s:ℤ)-1) 4 3 (C2W s) (C2Q s) (C2B s) := by
  refine ⟨by omega,by omega,⟨(west s).toFun (PHigh s),by geo⟩,by geo,?_⟩
  rw [shiftedDebt,show pathDebt (4,4) (2,8) 4=0 by decide]
  omega

theorem firstBreach {s : ℕ} (big : 2≤s) :
    WMove (N s) (C2W s) (C2Q s) (C2B s) (C2U s) (C2Q s) := by king

/-- The geodesic penetration has a unique real reply. Reserve s-1,
    not just a particular geometric pair at that reserve, is lost. -/
theorem afterFirstBreach {s : ℕ} (big : 2≤s) (f : P) :
    BMove (N s) (C2U s) (C2Q s) (C2B s) f ↔ f=C2F s := by
  change BMove (N s) (tile (s,s) (1,9)) (tile (s,s) (-2,7)) (tile (s,s) (-1,9)) f ↔ _
  rw [realTileReplies,show localReplies (1,9) (-2,7) (-1,9)=[(-1,10)] by decide]
  constructor
  · rintro ⟨a,mem,rfl,_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst a
    rfl
  · rintro rfl
    exact ⟨(-1,10),by decide,rfl,by geo⟩

theorem unpaidOnFirstBreach {s : ℕ} (big : 2≤s) {f : P}
    (r : BMove (N s) (C2U s) (C2Q s) (C2B s) f) :
    trueDepth (N s) f=(s:ℤ)-2 ∧ unpaid s 5 3 (C2U s) f=1 := by
  obtain rfl := (afterFirstBreach big f).mp r
  have k : trueDepth (N s) (C2F s)=(s:ℤ)-2 := by
    rw [translatedDepth,show trueDepth 9 (-1,10)= -2 by decide]
    omega
  refine ⟨k,?_⟩
  unfold unpaid
  rw [k,shiftedDebt,show pathDebt (4,4) (1,9) 5=0 by decide]
  omega

/-- This certifies actual reachability from the lower10 bank with its
    original counters. The short pair k=7 is an allowed black choice,
    not assumed to be forced by White at the earlier fork. -/
theorem firstBreachLine {s : ℕ} (big : 2≤s) :
    PaidLine s 0 0 (center s) (checkQ s) (tr s 4 6) 8 5 3
      (C2U s) (C2Q s) (C2F s) := by
  let q := place s (4,1)
  have n0 : BMove (N s) (W0 s) q (B0 s) (PHigh s) :=
    (shortMount (s:=s) (p:=(4,1)) (k:=7)
      (by simp [ShortRow]) (by unfold DefenseLine; decide) (by unfold DefenseLine; decide)).1
  have m1 : WMove (N s) (W0 s) q (PHigh s) (place s (3,7)) q := by
    unfold q
    king
  have b1 : BMove (N s) (place s (3,7)) q (PHigh s) (PLow s) := by
    unfold q
    exact replyOffRay (by geo) (by geo) (by geo) (by geo)
  have m2 : WMove (N s) (place s (3,7)) q (PLow s) (C2W s) q := by
    unfold q
    king
  have b2 : BMove (N s) (C2W s) q (PLow s) (PHigh s) := by
    unfold q
    exact replyOffRay (by geo) (by geo) (by geo) (by geo)
  have p0 := PaidLine.step (bankActual s) (queenOne (s:=s)) n0 (by geo)
  have p1 := PaidLine.step p0 m1 b1 (by unfold q;geo)
  have p2 := PaidLine.step p1 m2 b2 (by unfold q;geo)
  have p3 := PaidLine.step p2 (queenTwo big) ((afterQueenTwo big _).mpr rfl) (by geo)
  have p4 := PaidLine.step p3 (firstBreach big) ((afterFirstBreach big _).mpr rfl) (by geo)
  simpa [jStep,zStep,placeEq] using p4

#print axioms afterQueenTwo
#print axioms queenTwoFence
#print axioms afterFirstBreach
#print axioms unpaidOnFirstBreach
#print axioms firstBreachLine
end OMA.S_oeis_a225551.SolLower11
