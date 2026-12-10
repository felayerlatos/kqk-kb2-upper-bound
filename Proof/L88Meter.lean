import L87Trace

namespace OMA.S_oeis_a225551.SolLower88
open SolLower86 SolLower87

set_option linter.unusedSimpArgs false

def cap88 (v : ℕ) : Fin 6 := ⟨min 5 v,by omega⟩

theorem capPlus88 (v a : ℕ) : cap88 ((cap88 v).val+a)=cap88 (v+a) := by
  apply Fin.ext
  change min 5 (min 5 v+a)=min 5 (v+a)
  omega

inductive Meter88 where
  | uncharged
  | active (previous : Option (Fin 6)) (current : Fin 6)
  deriving DecidableEq, Repr

def compress88 : Meter87 → Meter88
  | .empty => .uncharged
  | .openGap a r => .active (r.head?.map cap88) (cap88 a)

def enough88 (p : Option (Fin 6)) (a : Fin 6) : Prop :=
  2≤a.val ∧ match p with
    | none => True
    | some b => 5≤a.val+b.val

instance (p : Option (Fin 6)) (a : Fin 6) : Decidable (enough88 p a) := by
  cases p <;> unfold enough88 <;> infer_instance

/-- Check BEFORE overwriting previous. The current and previous
values are capped separately. A cheap Queen does not reset either. -/
def tick88 (m : Meter88) (t : Mark86) : Option Meter88 :=
  match m with
  | .uncharged => if t=.paid then some (.active none (cap88 0)) else some .uncharged
  | .active p a =>
    if t=.paid then
      if enough88 p a then some (.active (some a) (cap88 0)) else none
    else some (.active p (cap88 (a.val+weight86 t)))

theorem enoughExact88 (a : ℕ) (r : List ℕ) :
    enough88 (r.head?.map cap88) (cap88 a) ↔ 2≤a ∧ NextHead87 a r := by
  cases r with
  | nil =>
    simp [enough88,cap88,NextHead87] <;> omega
  | cons b bs =>
    simp [enough88,cap88,NextHead87] <;> omega

theorem ticksAdvance88 {m r : Meter87} {t : Mark86} (h : Advance87 m t r) :
    tick88 (compress88 m) t=some (compress88 r) := by
  cases h with
  | before ne => simp [tick88,compress88,ne]
  | first => simp [tick88,compress88]
  | grow ne => simp [tick88,compress88,ne,capPlus88]
  | closeGap lt pair =>
    have ok := (enoughExact88 _ _).2 ⟨lt,pair⟩
    simp [tick88,compress88,ok]

theorem reconstruct88 {m : Meter87} {t : Mark86} {c : Meter88}
    (h : tick88 (compress88 m) t=some c) :
    ∃ m',Advance87 m t m' ∧ compress88 m'=c := by
  cases m with
  | empty =>
    by_cases fee : t=.paid
    · subst t
      exact ⟨_,.first,by simpa [tick88,compress88] using h⟩
    · exact ⟨_,.before fee,by simpa [tick88,compress88,fee] using h⟩
  | openGap a r =>
    by_cases fee : t=.paid
    · subst t
      have good : enough88 (r.head?.map cap88) (cap88 a) := by
        by_contra! b
        simp [tick88,compress88,b] at h
      have p := (enoughExact88 a r).1 good
      exact ⟨_,.closeGap p.1 p.2,by simpa [tick88,compress88,good] using h⟩
    · exact ⟨_,.grow fee,by simpa [tick88,compress88,fee,capPlus88] using h⟩

inductive History88 : List Mark86 → Meter88 → Prop where
  | nil : History88 [] .uncharged
  | step {r : List Mark86} {m d : Meter88} {t : Mark86} :
      History88 r m → tick88 m t=some d → History88 (t::r) d

theorem oldHistory88 {r : List Mark86} {m : Meter87} (h : GatePath87 r m) :
    History88 r (compress88 m) := by
  induction h with
  | nil => exact .nil
  | step _ next ih => exact .step ih (ticksAdvance88 next)

theorem restoreHistory88 {r : List Mark86} {m : Meter88} (h : History88 r m) :
    ∃ v,GatePath87 r v ∧ compress88 v=m := by
  induction h with
  | nil => exact ⟨.empty,.nil,rfl⟩
  | step _ advance ih =>
    obtain ⟨old,h,eq⟩ := ih
    rw [←eq] at advance
    obtain ⟨final,g,c⟩ := reconstruct88 advance
    exact ⟨final,.step h g,c⟩

theorem settleHistory88 {r : List Mark86} {m : Meter88} (h : History88 r m) :
    GapPairs86 (gapWeights86 3 r) := by
  obtain ⟨v,g,_⟩ := restoreHistory88 h
  exact gatePairs87 g

theorem afterCreditAllowed88 {p : Option (Fin 6)} {a : Fin 6}
    (old : ∀ b,p=some b → 2≤b.val) (credit : 3≤a.val) :
    tick88 (.active p a) .paid=some (.active (some a) (cap88 0)) := by
  have good : enough88 p a := by
    refine ⟨by omega,?_⟩
    cases p with
    | none => trivial
    | some b =>
      have k := old b rfl
      simp
      omega
  simp [tick88,good]

#print axioms enoughExact88
#print axioms ticksAdvance88
#print axioms reconstruct88
#print axioms settleHistory88
#print axioms afterCreditAllowed88
end OMA.S_oeis_a225551.SolLower88
