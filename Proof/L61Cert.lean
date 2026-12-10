import L60Match
import L58Frames

namespace OMA.S_oeis_a225551.SolLower61
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower47
open SolLower51 SolLower52 SolLower53 SolLower57 SolLower58 SolLower60
open private legalOff57 from L57Vane
open private notBoth57 from L57Vane
set_option linter.unnecessarySeqFocus false

def Local61 (p : P45) : Prop := -3≤p.1 ∧ p.1≤3 ∧ -2≤p.2 ∧ p.2≤3

instance (p : P45) : Decidable (Local61 p) := by unfold Local61; infer_instance
instance (q p : P45) : Decidable (DefenseLine q p) := by unfold DefenseLine; infer_instance
instance (a b : P45) : Decidable (KAdj a b) := by unfold KAdj; infer_instance
instance (b a c : P45) : Decidable (spans57 b a c) := by unfold spans57; infer_instance

/-- A static reserve for King-only turns, checked by spanning
pairs of off-ray neighbors. The list remains fixed while the
Queen does. -/
def Static61 (q : P45) (R : List P45) : Prop :=
  (∀ z ∈ R, ¬DefenseLine q z) ∧
  (∀ z ∈ R, ∃ a ∈ R, ∃ c ∈ R, KAdj z a ∧ KAdj z c ∧ spans57 z a c)

def shapeCheck61 (q : P45) (R : List P45) : Bool :=
  R.all fun z =>
    decide (Local61 z ∧ ¬DefenseLine q z) &&
      R.any (fun a => R.any (fun c => decide (KAdj z a ∧ KAdj z c ∧ spans57 z a c)))

theorem checkShape61 {q : P45} {R : List P45} (h : shapeCheck61 q R = true) :
    (∀ z ∈ R, Local61 z) ∧ Static61 q R := by
  unfold shapeCheck61 at h
  have hx (z : P45) (hz : z ∈ R) := (List.all_eq_true.mp h) z hz
  refine ⟨fun z hz => (of_decide_eq_true (Bool.and_eq_true_iff.mp (hx z hz)).1).1,
          fun z hz => (of_decide_eq_true (Bool.and_eq_true_iff.mp (hx z hz)).1).2, ?_⟩
  intro z hz
  obtain ⟨a,ha,oka⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (hx z hz)).2
  obtain ⟨c,hc,okc⟩ := List.any_eq_true.mp oka
  exact ⟨a,ha,c,hc,of_decide_eq_true okc⟩

structure Pack61 where
  a : P45
  c : P45
  left : List P45
  right : List P45
deriving Inhabited

def altCheck61 (q f : P45) (R : List P45) : Bool :=
  decide (Local61 f) && (decide (f=q) || (R.contains f && shapeCheck61 q R))

def packCheck61 (q : P45) (v : Pack61) : Bool :=
  decide (KAdj (0,0) v.a ∧ KAdj (0,0) v.c ∧ spans57 (0,0) v.a v.c) &&
    (altCheck61 q v.a v.left && altCheck61 q v.c v.right)

def Ready61 (q f : P45) (R : List P45) : Prop :=
  Local61 f ∧ (f=q ∨ (f ∈ R ∧ (∀ z ∈ R, Local61 z) ∧ Static61 q R))

theorem checkAlt61 {q f : P45} {R : List P45} (h : altCheck61 q f R = true) :
    Ready61 q f R := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true u,?_⟩
  rcases Bool.or_eq_true_iff.mp v with eq|rem
  · exact Or.inl (of_decide_eq_true eq)
  · obtain ⟨mem,shape⟩ := Bool.and_eq_true_iff.mp rem
    exact Or.inr ⟨List.contains_iff_mem.mp mem,checkShape61 shape⟩

theorem checkPack61 {q : P45} {v : Pack61} (h : packCheck61 q v = true) :
    KAdj (0,0) v.a ∧ KAdj (0,0) v.c ∧ spans57 (0,0) v.a v.c ∧
      Ready61 q v.a v.left ∧ Ready61 q v.c v.right := by
  obtain ⟨basic,checks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true basic
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp checks
  exact ⟨h₁,h₂,h₃,checkAlt61 l,checkAlt61 r⟩

#print axioms checkPack61
end OMA.S_oeis_a225551.SolLower61


