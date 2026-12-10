import L68BankRoot

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45
set_option linter.unnecessarySeqFocus false

/-- Physical credit on every actual face; during a stock-backed Queen
step it never falls. Equality at a face requires actual outward drift. -/
theorem stockSlack68 {n : ℕ} {F : R45} {b f : P45} {s : Side42} (rep : KAdj b f) :
    sideDist42 n s b-F s≤sideDist42 n s f-dec68 F none s ∧
    (sideDist42 n s b-F s=sideDist42 n s f-dec68 F none s →
      sideDist42 n s f+1=sideDist42 n s b) := by
  have hop := (abs_le.mp (kingSide42 (n:=n) s rep)).2
  simp [dec68]
  omega

/-- This is a necessary condition on two successive actual replies,
not an assertion that White can force it. To lose the new stock just
one King turn after paying, Black must have started exactly tight on
a face and then moved out on that *one* face twice in succession.
It is the same face whose stock actually failed. -/
theorem stockBreak68 {n : ℕ} {F : R45} {b f g : P45}
    (front : floors45 n F b) (pay : KAdj b f) (king : KAdj f g)
    (lost : ¬Stock68 n (fun s => F s-2) g) :
    ∃ s, sideDist42 n s b=F s ∧
      sideDist42 n s f+1=sideDist42 n s b ∧ sideDist42 n s g+1=sideDist42 n s f := by
  classical
  unfold Stock68 at lost
  push Not at lost
  obtain ⟨s,h⟩ := lost
  have prev := front s
  have p := (abs_le.mp (kingSide42 (n:=n) s pay)).2
  have k := (abs_le.mp (kingSide42 (n:=n) s king)).2
  refine ⟨s,?_⟩
  omega

/-- If the first reply uses a distinct direction on each face that
was tight, no very next King reply can lose the paid stock. This
suffices to carry the credit through any intervening stock-paid
Queen run by the monotonicity in stockSlack68. -/
theorem bankOneKing68 {n : ℕ} {F : R45} {b f g : P45}
    (front : floors45 n F b) (pay : KAdj b f) (king : KAdj f g)
    (no : ∀ s, sideDist42 n s b=F s →
      sideDist42 n s f+1≠sideDist42 n s b) :
      Stock68 n (fun s => F s-2) g := by
  by_contra h
  obtain ⟨s,edge,first,_⟩ := stockBreak68 front pay king h
  exact no s edge first

/-- Present-state test for retaining the stock through a
King step. Only the faces with exactly one spare layer matter. -/
theorem kingStockIff68 {n : ℕ} {F : R45} {b f : P45}
    (full : Stock68 n F b) (hop : KAdj b f) :
    Stock68 n F f ↔ ∀ s, sideDist42 n s b=F s+1 →
      sideDist42 n s b≤sideDist42 n s f := by
  constructor
  · intro next s h
    rw [h]
    exact next s
  · intro safe s
    have old := full s
    have step := (abs_le.mp (kingSide42 (n:=n) s hop)).2
    by_cases atOne : sideDist42 n s b=F s+1
    · have inwards := safe s atOne
      omega
    · omega

/-- Within the certified width, the dangerous layer-one faces
cannot be opposite, so the selector needs at most two simultaneous
perpendicular non-outward constraints. -/
theorem kingCriticalAxes68 {n : ℕ} {F : R45} {b : P45} (room : width45 n F) :
    (¬(sideDist42 n .west b=F .west+1 ∧ sideDist42 n .east b=F .east+1)) ∧
    (¬(sideDist42 n .south b=F .south+1 ∧ sideDist42 n .north b=F .north+1)) := by
  constructor
  · have h := room.1
    simp [sideDist42]
    omega
  · have h := room.2
    simp [sideDist42]
    omega

#print axioms kingStockIff68
#print axioms kingCriticalAxes68

#print axioms stockSlack68
#print axioms stockBreak68
#print axioms bankOneKing68
end OMA.S_oeis_a225551.SolLower68