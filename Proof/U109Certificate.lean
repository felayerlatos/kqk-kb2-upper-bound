import U109Core

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper94 SolUpper98 SolUpper99
open EdgeBridge (After)
set_option maxHeartbeats 10500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev Goal109 (t : ℕ) (a : Local98) :=
  Win (board98 t) (3*t-a.j) (a.s,a.s) (at98 t a.q) (at98 t a.b)

def bounded109 (a : Local98) : Prop :=
  1≤a.s ∧ a.s≤5 ∧ a.j≤20 ∧ box94 8 a.q ∧ box94 8 a.b
instance (a : Local98) : Decidable (bounded109 a) := by unfold bounded109;infer_instance

def next109 (a : Local98) (u : Option P45) : Local98 := prepared98 a u

def legalPrep109 (a : Local98) (u : Option P45) : Bool :=
  match u with
  | none => decide (a.s<5)
  | some q => decide (box94 8 q) && feasibleQ98 a.q a.b q

def children109 (a : Local98) (u : Option P45) : List P45 :=
  menu98 (next109 a u).q a.b

def stepCheck109 (a : Local98) (u : Option P45) (F : List P45) : Bool :=
  decide (bounded109 a) && legalPrep109 a u && decide (children109 a u=F) &&
    !(children109 a u).isEmpty && (children109 a u).all
      (fun f => decide (f≠(next109 a u).q))

def localGoals109 (t : ℕ) (a : Local98) : List P45 → Prop
  | [] => True
  | b::bs => Goal109 t {a with b:=b} ∧ localGoals109 t a bs

private theorem oneOf109 {t : ℕ} {a : Local98} {b : P45} {F : List P45}
    (z : localGoals109 t a F) (y : b∈F) :
    Goal109 t {a with b:=b} := by
  induction F with
  | nil => simp at y
  | cons f T ih =>
    simp only [List.mem_cons] at y
    rcases y with rfl|e
    · exact z.1
    · exact ih z.2 e

private theorem prep109 {t : ℕ} {a : Local98} {u : Option P45}
    (big : 16≤t) (bd : bounded109 a) (works : legalPrep109 a u=true) :
    (1≤(next109 a u).s ∧ (next109 a u).s≤5) ∧ box94 8 (next109 a u).q ∧
      WMove (board98 t) (a.s,a.s) (at98 t a.q) (at98 t a.b)
        ((next109 a u).s,(next109 a u).s) (at98 t (next109 a u).q) := by
  have sk : 1≤a.s ∧ a.s≤5 := ⟨bd.1,bd.2.1⟩
  cases u with
  | none =>
    have adv : a.s<5 := by simpa [legalPrep109] using works
    simpa [next109,prepared98] using And.intro (show 1≤a.s+1 ∧ a.s+1≤5 by omega)
      (And.intro bd.2.2.2.1 (king109 big ⟨sk.1,adv⟩ bd.2.2.2.1 bd.2.2.2.2))
  | some u =>
    simp [legalPrep109] at works
    simpa [next109,prepared98] using And.intro sk
      (And.intro works.1 (queen109 big sk bd.2.2.2.1 works.1 works.2))

/-- A certified local AND node. Every actual move of Black must be a
named child with its own continuation at one fewer White move. -/
theorem oneStep109 {t : ℕ} (big : 16≤t) {a : Local98} {u : Option P45} {F : List P45}
    (ok : stepCheck109 a u F=true) (kids : localGoals109 t (next109 a u) F) :
    Goal109 t a := by
  simp only [stepCheck109,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨bd,legal⟩,same⟩,live⟩,safe⟩ := ok
  obtain ⟨sk,qb,mv⟩ := prep109 big bd legal
  have live' : children109 a u≠[] := by simpa using live
  have clock : (next109 a u).j=a.j+1 := rfl
  have eq : (3*t-(next109 a u).j)+1=3*t-a.j := by have j:=bd.2.2.1;omega
  unfold Goal109
  rw [←eq]
  refine ⟨_,_,mv,after109 big sk qb bd.2.2.2.2 live' ?_⟩
  intro f hit
  have nf := safe f hit
  have g := oneOf109 (b:=f) kids (by rwa [←same])
  simpa [Goal109] using And.intro nf g

def dockCheck109 (a : Local98) (m : Bool) : Prop :=
  a.j≤20 ∧ box94 8 a.q ∧ a.q.1+a.q.2≤2 ∧ box94 8 (anchor98 m a.q) ∧
  a.b∈menu98 a.q (anchor98 m a.q) ∧
  ((a.s=4 ∧ cost98 m a.q≤-(a.j:ℤ)) ∨
   (a.s=5 ∧ -22≤rayWeight109 m a.q ∧ cost98 m a.q-1≤-(a.j:ℤ)))

instance (a : Local98) (m : Bool) : Decidable (dockCheck109 a m) := by
  unfold dockCheck109;infer_instance

theorem dockWin109 {t : ℕ} (big : 16≤t) {a : Local98} {m : Bool}
    (yes : dockCheck109 a m) : Goal109 t a := by
  obtain ⟨j,q,s,anc,reply,h|h⟩ := yes
  · have a0 := westGate98 big m a.q (3*t-a.j) q s (by omega)
    have b0 := ((menu109 big (s:=4) (by decide) q anc).2 reply)
    simpa [Goal109,h.1] using (a0.2 _ b0).2
  · have a0 := fiveGate109 big (k:=3*t-a.j) m q s h.2.1 (by omega)
    have b0 := ((menu109 big (s:=5) (by decide) q anc).2 reply)
    simpa [Goal109,h.1] using (a0.2 _ b0).2

theorem knownLow109 {t j : ℕ} (big : 16≤t) (m : Bool) (cash : j≤10) :
    Goal109 t ⟨4,j,(2,0), (if m then (0,-1) else (-1,-1))⟩ := by
  have Eq : (3*t-10)≤3*t-j := by omega
  cases m
  · exact liftBudget (centerCheckLow98 big).2.2 Eq
  · exact liftBudget (centerDown99 big) Eq

#print axioms oneStep109
#print axioms dockWin109
#print axioms knownLow109
end OMA.S_oeis_a225551.SolUpper109
