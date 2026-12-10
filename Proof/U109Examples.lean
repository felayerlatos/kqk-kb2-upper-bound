import U109Joint

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolUpper100 SolUpper107 SolUpper108
set_option linter.unnecessarySeqFocus false

theorem pivot343109 {f g : ℤ} (F : 84≤f ∧ f≤86) (G : 42≤g ∧ g≤44) :
    Win 343 253 (84,87) (87,86) (f,g) := by
  refine pivotClosed107 (by unfold OnBoard;decide)
    (Or.inl (show sw100 343 87 86 f g by simp [sw100,OnBoard];omega)) ?_
  have fx : f=84 ∨ f=85 ∨ f=86 := by omega
  have gy : g=42 ∨ g=43 ∨ g=44 := by omega
  rcases fx with rfl|rfl|rfl <;> rcases gy with rfl|rfl|rfl <;>
    unfold pivotReady107 lag107 <;> decide

theorem hook343109 {f g : ℤ} (F : 41≤f ∧ f≤43) (G : 40≤g ∧ g≤42) :
    Win 343 253 (42,87) (44,86) (f,g) := by
  refine wingWin108 (n:=343) (k:=253) (r:=86) (j:=42) (c:=44) (by unfold OnBoard;decide) ?_
  have fx : f=41 ∨ f=42 ∨ f=43 := by omega
  have gy : g=40 ∨ g=41 ∨ g=42 := by omega
  rcases fx with rfl|rfl|rfl <;> rcases gy with rfl|rfl|rfl <;>
    unfold hookReady108 wingM108 <;> decide

theorem pivot655109 {f g : ℤ} (F : 161≤f ∧ f≤163) (G : 81≤g ∧ g≤83) :
    Win 655 487 (163,165) (164,164) (f,g) := by
  refine pivotClosed107 (by unfold OnBoard;decide)
    (Or.inl (show sw100 655 164 164 f g by simp [sw100,OnBoard];omega)) ?_
  have fx : f=161 ∨ f=162 ∨ f=163 := by omega
  have gy : g=81 ∨ g=82 ∨ g=83 := by omega
  rcases fx with rfl|rfl|rfl <;> rcases gy with rfl|rfl|rfl <;>
    unfold pivotReady107 lag107 <;> decide

theorem hook655109 {f g : ℤ} (F : 80≤f ∧ f≤82) (G : 79≤g ∧ g≤81) :
    Win 655 487 (81,165) (83,164) (f,g) := by
  refine wingWin108 (n:=655) (k:=487) (r:=164) (j:=81) (c:=83) (by unfold OnBoard;decide) ?_
  have fx : f=80 ∨ f=81 ∨ f=82 := by omega
  have gy : g=79 ∨ g=80 ∨ g=81 := by omega
  rcases fx with rfl|rfl|rfl <;> rcases gy with rfl|rfl|rfl <;>
    unfold hookReady108 wingM108 <;> decide


/-- The first move of the portable 39-board positive witness is itself
a scalable legal alternative. No claim about its five remaining
games is made by this theorem. -/
theorem highFirst109 {a : ℕ} (big : 4≤a) :
    let n := 8*a+7
    let x : ℤ := 2*(a:ℤ)-2
    WMove n (x,x+5) (x+2,x+4) (x,x-1) (x,x+5) (x+1,x+3) ∧
    (∀ f g : ℤ, BMove n (x,x+5) (x+1,x+3) (x,x-1) (f,g) ↔
      (f=x-1 ∧ (g=x-2 ∨ g=x-1 ∨ g=x)) ∨ (f=x ∧ (g=x-2 ∨ g=x))) := by
  dsimp only
  let x : ℤ := 2*(a:ℤ)-2
  change WMove (8*a+7) (x,x+5) (x+2,x+4) (x,x-1) (x,x+5) (x+1,x+3) ∧ _
  refine ⟨queenUnit108 (by simp [OnBoard];dsimp [x];omega)
    (by simp [KAdj,ne_eq,Prod.ext_iff] <;> omega)
    (by simp [Prod.ext_iff] <;> omega) (by simp [Prod.ext_iff] <;> omega),?_⟩
  intro f g
  have E : BMove (8*a+7) (x,x+5) (x+1,x+3) (x,x-1) (f,g) ↔
      KAdj (x,x-1) (f,g) ∧ sw100 (8*a+7) (x+1) (x+3) f g :=
    swReplies100 (by omega) (by simp [sw100,OnBoard];dsimp [x];omega)
  change BMove (8*a+7) (x,x+5) (x+1,x+3) (x,x-1) (f,g) ↔ _
  rw [E]
  constructor
  · rintro ⟨adj,on,lo,hi,off⟩
    simp [KAdj,ne_eq,Prod.ext_iff,abs_le] at adj
    change (f=x-1 ∧ (g=x-2 ∨ g=x-1 ∨ g=x)) ∨ (f=x ∧ (g=x-2 ∨ g=x))
    omega
  · intro steps
    change (f=x-1 ∧ (g=x-2 ∨ g=x-1 ∨ g=x)) ∨ (f=x ∧ (g=x-2 ∨ g=x)) at steps
    simp [KAdj,ne_eq,Prod.ext_iff,abs_le,sw100,OnBoard]
    dsimp [x] at *
    omega

#print axioms pivot343109
#print axioms hook343109
#print axioms pivot655109
#print axioms hook655109
#print axioms highFirst109
end OMA.S_oeis_a225551.SolUpper109
