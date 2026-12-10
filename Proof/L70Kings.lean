import L70Debt

namespace OMA.S_oeis_a225551.SolLower70

open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

/-- Coordinates are relative to the common old black square.  The
face tag is fixed before White makes any of the remaining moves. -/
inductive Queue70 : Side42 → P45 → P45 → Prop
  | southEntry : Queue70 .south (2,0) (0,-1)
  | southChase : Queue70 .south (1,1) (1,-1)
  | westEntry : Queue70 .west (2,0) (-1,1)
  | westUp : Queue70 .west (1,1) (-1,2)
  | westDown : Queue70 .west (1,2) (-1,1)

def ringShelf70 : List P45 := shelfTwo69 ++ [(0,2)]

abbrev hall70 (n : ℕ) (O : P45) : R45 := frame69 n O twoMargin69

theorem hallDeep70 {n : ℕ} {O : P45} (room : Room69 n O) :
    ∀ s, 2≤hall70 n O s := by
  intro s
  have v := room s
  cases s <;> simp [frame69,twoMargin69] <;> omega

theorem queueDebt70 {n : ℕ} {O w b : P45} {a : Side42}
    (c : Queue70 a w b) : OneDebt70 n (hall70 n O) a (add45 O b) := by
  cases c <;> constructor
  all_goals
    first
    | (intro s h; cases s <;> simp_all [frame69,twoMargin69,sideDist42,add45] <;> omega)
    | (intro s; cases s <;> simp [frame69,twoMargin69,sideDist42,add45] <;> omega)

theorem queueApart70 {O w b : P45} {a : Side42} (c : Queue70 a w b) :
    Apart (add45 O w) (add45 O b) := by
  cases c <;> simp [Apart,add45] <;> omega

theorem shelfHold70 {n k : ℕ} {O U f : P45}
    (room : Room69 n O) (hf : f∈ringShelf70) :
    Keep45 n (floors45 n (hall70 n O)) (add45 O qTwo69) k U (add45 O f) := by
  have hold := keepRelative69 (k:=k) (w:=sub45 O U) room
    (by decide : reserveCheck69 qTwo69 ringShelf70=true)
    (by decide : roomCheck69 twoMargin69 ringShelf70=true) hf
  rw [addSub61] at hold
  exact hold

theorem shelfReply70 {n : ℕ} {O U b f : P45}
    (room : Room69 n O) (adj : KAdj b f)
    (tile : f∈ringShelf70) (away : ¬close57 (add45 O f) U) :
    BMove n U (add45 O qTwo69) (add45 O b) (add45 O f) := by
  have check : roomCheck69 twoMargin69 ringShelf70=true := by decide
  have ht : small69 f ∧ fits69 twoMargin69 f :=
    of_decide_eq_true ((List.all_eq_true.mp check) f tile)
  have shape := reserveCertified69 (by decide : reserveCheck69 qTwo69 ringShelf70=true)
  have h : KAdj (add45 O b) (add45 O f) := by
    simpa [add45,KAdj,abs_le,Prod.ext_iff] using adj
  refine (legalOff57 (placed69 room ht.1) h away ?_).1
  intro bad
  have rel := (rayShift61 O (add45 O qTwo69) f).mpr bad
  rw [subAdd61] at rel
  exact shape.1 f tile rel

theorem warmFromShelf70 {n k : ℕ} {O U f : P45} (room : Room69 n O)
    (tile : f∈ringShelf70) (box : 0≤f.1 ∧ f.1≤3 ∧ 0≤f.2 ∧ f.2≤3) :
    Warm70 n k (hall70 n O) U (add45 O qTwo69) (add45 O f) := by
  refine ⟨?_,shelfHold70 room tile⟩
  intro s
  cases s <;> simp [frame69,twoMargin69,sideDist42,add45] <;> omega

def ColdAfter70 (O : P45) (a : Side42) (U f : P45) : Prop :=
  ∃ u b, U=add45 O u ∧ f=add45 O b ∧ Queue70 a u b

/-- Every legal king move from the southern entry either restores the
stock at once or enters one precisely named cold seat. -/
theorem southFirstKing70 {n k : ℕ} {O U : P45} (room : Room69 n O)
    (step : KAdj (add45 O (2,0)) U)
    (far : ¬close57 (add45 O (0,-1)) U) :
    ∃ f, BMove n U (add45 O qTwo69) (add45 O (0,-1)) f ∧
      (Warm70 n k (hall70 n O) U (add45 O qTwo69) f ∨
        (U=add45 O (1,1) ∧ f=add45 O (1,-1))) := by
  by_cases pin : U=add45 O (1,1)
  · rw [pin]
    have a : ¬close57 (add45 O (1,-1)) (add45 O (1,1)) := by simp [add45,close57]
    exact ⟨_,shelfReply70 room (by decide) (by decide) a,Or.inr ⟨rfl,rfl⟩⟩
  · have a : ¬close57 (add45 O (0,0)) U := by
      simp [KAdj,abs_le,add45] at step
      simp [close57,abs_le,add45] at far ⊢
      simp [add45,Prod.ext_iff] at pin
      omega
    exact ⟨_,shelfReply70 room (by decide) (by decide) a,
      Or.inl (warmFromShelf70 room (by decide) (by decide))⟩

/-- The western column seats use two hot landing options in the
next column. Only the unique common White screen can keep the
selected West debt open. -/
theorem westLowKing70 {n k : ℕ} {O U : P45} (room : Room69 n O)
    (far : ¬close57 (add45 O (-1,1)) U) :
    ∃ f, BMove n U (add45 O qTwo69) (add45 O (-1,1)) f ∧
      (Warm70 n k (hall70 n O) U (add45 O qTwo69) f ∨ ColdAfter70 O .west U f) := by
  by_cases pin : U=add45 O (1,1)
  · rw [pin]
    have near : ¬close57 (add45 O (-1,2)) (add45 O (1,1)) := by simp [add45,close57]
    exact ⟨_,shelfReply70 room (by decide) (by decide) near,
      Or.inr ⟨_,_,rfl,rfl,Queue70.westUp⟩⟩
  · have choice : ¬close57 (add45 O (0,0)) U ∨ ¬close57 (add45 O (0,2)) U := by
      by_contra! blocked
      simp [close57,add45,abs_le] at blocked far
      simp [add45,Prod.ext_iff] at pin
      omega
    rcases choice with a|a
    · exact ⟨_,shelfReply70 room (by decide) (by decide) a,
        Or.inl (warmFromShelf70 room (by decide) (by decide))⟩
    · exact ⟨_,shelfReply70 room (by decide) (by decide) a,
        Or.inl (warmFromShelf70 room (by decide) (by decide))⟩

theorem westHighKing70 {n k : ℕ} {O U : P45} (room : Room69 n O)
    (step : KAdj (add45 O (1,1)) U)
    (far : ¬close57 (add45 O (-1,2)) U) :
    ∃ f, BMove n U (add45 O qTwo69) (add45 O (-1,2)) f ∧
      (Warm70 n k (hall70 n O) U (add45 O qTwo69) f ∨ ColdAfter70 O .west U f) := by
  by_cases pin : U=add45 O (1,2)
  · rw [pin]
    have near : ¬close57 (add45 O (-1,1)) (add45 O (1,2)) := by simp [add45,close57]
    exact ⟨_,shelfReply70 room (by decide) (by decide) near,
      Or.inr ⟨_,_,rfl,rfl,Queue70.westDown⟩⟩
  · have choice : ¬close57 (add45 O (0,2)) U ∨ ¬close57 (add45 O (0,3)) U := by
      by_contra! blocked
      simp [close57,add45,abs_le] at blocked far
      simp [KAdj,abs_le,add45] at step
      simp [add45,Prod.ext_iff] at pin
      omega
    rcases choice with a|a
    · exact ⟨_,shelfReply70 room (by decide) (by decide) a,
        Or.inl (warmFromShelf70 room (by decide) (by decide))⟩
    · exact ⟨_,shelfReply70 room (by decide) (by decide) a,
        Or.inl (warmFromShelf70 room (by decide) (by decide))⟩

theorem queueKing70 {n k : ℕ} {O w b U : P45} {a : Side42}
    (room : Room69 n O) (queue : Queue70 a w b)
    (step : KAdj (add45 O w) U)
    (far : ¬close57 (add45 O b) U) :
    ∃ f, BMove n U (add45 O qTwo69) (add45 O b) f ∧
      (Warm70 n k (hall70 n O) U (add45 O qTwo69) f ∨ ColdAfter70 O a U f) := by
  cases queue with
  | southEntry =>
    obtain ⟨f,rep,h⟩ := southFirstKing70 room step far
    exact ⟨f,rep,h.imp id (fun h => ⟨_,_,h.1,h.2,Queue70.southChase⟩)⟩
  | southChase =>
    obtain ⟨f,rep,stock,keep⟩ := kingWouldReturn69 room (Ne.symm step.1) far
    exact ⟨f,rep,Or.inl ⟨stock,keep⟩⟩
  | westEntry => exact westLowKing70 room far
  | westUp => exact westHighKing70 room step far
  | westDown => exact westLowKing70 room far

#print axioms queueDebt70
#print axioms southFirstKing70
#print axioms queueKing70
end OMA.S_oeis_a225551.SolLower70