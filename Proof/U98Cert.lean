import U98Local

namespace OMA.S_oeis_a225551.SolUpper98
open SolLower45 SolUpper94
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 7000000

def anchor98 (m : Bool) (q : P45) :=
  add45 q (if m then (-1,-2) else (-2,-1))

def cost98 (m : Bool) (q : P45) : ℤ :=
  if m then 2*q.1+q.2-12 else q.1+2*q.2-12

/-- Exact callback into the existing west descent, or into its genuine
transposition after the queen has already left b1. -/
abbrev Gate98 (t : ℕ) : Prop :=
  ∀ (m : Bool) (q : P45) (k : ℕ), box94 8 q → q.1+q.2≤2 →
    3*(t:ℤ)+cost98 m q≤(k:ℤ) →
    After (board98 t) k (4,4) (at98 t q) (at98 t (anchor98 m q))

structure Local98 where
  s : ℤ
  j : ℕ
  q : P45
  b : P45

inductive Plan98
  | dock (m : Bool)
  | arm (m : Bool) (u : P45)
  | step (u : Option P45) (kids : List (P45 × Plan98))

def bound98 (a : Local98) : Prop :=
  1≤a.s ∧ a.s≤4 ∧ a.j≤20 ∧ box94 8 a.q ∧ box94 8 a.b

instance (a : Local98) : Decidable (bound98 a) := by
  unfold bound98
  infer_instance

def prep98 (a : Local98) (m : Option P45) : Bool :=
  match m with
  | none => decide (a.s<4)
  | some u => decide (box94 8 u) && feasibleQ98 a.q a.b u

def prepared98 (a : Local98) (m : Option P45) : Local98 :=
  ⟨if m.isSome then a.s else a.s+1,a.j+1,m.getD a.q,a.b⟩

def valid98 : ℕ → Local98 → Plan98 → Bool
  | 0,_,_ => false
  | d+1,a,p => decide (bound98 a) && match p with
    | .dock m => decide (a.s=4 ∧ a.q.1+a.q.2≤2 ∧ cost98 m a.q≤-(a.j:ℤ) ∧
        box94 8 (anchor98 m a.q) ∧ a.b∈menu98 a.q (anchor98 m a.q))
    | .arm m u => decide (a.s=4 ∧ u.1+u.2≤2 ∧ cost98 m u≤-(a.j:ℤ)-1 ∧
        box94 8 u ∧ a.b=anchor98 m u) && feasibleQ98 a.q a.b u
    | .step u kids =>
        let v := prepared98 a u
        prep98 a u && !(menu98 v.q a.b).isEmpty &&
        (menu98 v.q a.b).all (fun f => decide (f≠v.q) && kids.any
          (fun k => decide (k.1=f) && valid98 d {v with b:=f} k.2))

private theorem prepSound98 {t : ℕ} {a : Local98} {u : Option P45}
    (big : 16≤t) (bd : bound98 a) (legal : prep98 a u=true) :
    let v := prepared98 a u
    (1≤v.s ∧ v.s≤4) ∧ box94 8 v.q ∧
    WMove (board98 t) (a.s,a.s) (at98 t a.q) (at98 t a.b) (v.s,v.s) (at98 t v.q) := by
  have sk : 1≤a.s ∧ a.s≤4 := ⟨bd.1,bd.2.1⟩
  cases u with
  | none =>
    have adv : a.s<4 := by simpa [prep98] using legal
    simpa [prepared98] using And.intro (show 1≤a.s+1 ∧ a.s+1≤4 by omega)
      (And.intro bd.2.2.2.1 (king98 big ⟨sk.1,adv⟩ bd.2.2.2.1 bd.2.2.2.2))
  | some u =>
    simp [prep98] at legal
    simpa [prepared98] using And.intro sk
      (And.intro legal.1 (queen98 big sk bd.2.2.2.1 legal.1 legal.2))

/-- Verify the finite feeder, including all actual replies, before
using the parametrically verified receiver. j is 4 plus spent White
moves, so 3*t-j is the same original clock throughout. -/
theorem validSound98 {t : ℕ} (big : 16≤t) (gate : Gate98 t) (d : ℕ) {a : Local98} {p : Plan98}
    (yes : valid98 d a p=true) :
    Win (board98 t) (3*t-a.j) (a.s,a.s) (at98 t a.q) (at98 t a.b) := by
  induction d generalizing a p with
  | zero => simp [valid98] at yes
  | succ d ih =>
    have init : decide (bound98 a)=true := by
      cases p <;> simp only [valid98,Bool.and_eq_true] at yes <;> exact yes.1
    have bd : bound98 a := of_decide_eq_true init
    have enough : a.j≤20 := bd.2.2.1
    have sk : 1≤a.s ∧ a.s≤4 := ⟨bd.1,bd.2.1⟩
    have qbox := bd.2.2.2.1
    have bbox := bd.2.2.2.2
    cases p with
    | dock m =>
      simp only [valid98,Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨_,ex,sum,kp,an,h⟩ := yes
      have win := (gate m a.q (3*t-a.j) qbox sum (by omega)).2 _
        ((menuCorrect98 big (s:=4) (by omega) qbox an).2 h)
      simpa [ex] using win.2
    | arm m u =>
      simp only [valid98,Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨_,⟨ex,sum,kp,ub,eq⟩,go⟩ := yes
      have book := gate m u (3*t-(a.j+1)) ub sum (by omega)
      have mv := queen98 big sk qbox ub go
      have win : Win (board98 t) ((3*t-(a.j+1))+1) (a.s,a.s) (at98 t a.q) (at98 t a.b) :=
        by
          refine ⟨_,_,mv,?_⟩
          change After (board98 t) (3*t-(a.j+1)) (a.s,a.s) (at98 t u) (at98 t a.b)
          simpa only [ex,eq] using book
      rwa [show (3*t-(a.j+1))+1=3*t-a.j by omega] at win
    | step u kids =>
      simp only [valid98,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
        List.all_eq_true,List.any_eq_true] at yes
      obtain ⟨_,⟨go,live⟩,all⟩ := yes
      let v := prepared98 a u
      obtain ⟨sk',qb',mv⟩ := prepSound98 big bd go
      have win : Win (board98 t) ((3*t-(a.j+1))+1) (a.s,a.s) (at98 t a.q) (at98 t a.b) := by
        refine ⟨_,_,mv,afterMenu98 big sk' qb' bbox (by simpa [v] using live) ?_⟩
        intro f hf
        obtain ⟨ne,z,hz,eq,child⟩ := all f hf
        exact ⟨ne,by simpa [v,prepared98] using ih child⟩
      rwa [show (3*t-(a.j+1))+1=3*t-a.j by omega] at win

#print axioms prepSound98
#print axioms validSound98
end OMA.S_oeis_a225551.SolUpper98
