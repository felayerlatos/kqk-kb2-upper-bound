import L69Cert
import L72Basis

namespace OMA.S_oeis_a225551.SolLower81
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower72
open private legalOff57 from L57Vane
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def shapeQ81 : P45 := (0,1)
def Window81 (a : P45) : Prop := |a.1|≤4 ∧ |a.2|≤4
instance (a : P45) : Decidable (Window81 a) := by unfold Window81; infer_instance

/-- Relative local King pursuit, pessimistically allowing every
legal reply in the southern half-plane. Success is a single
specified target, not a change of abstract state only. -/
inductive Push81 (e : ℤ) : ℕ → P45 → P45 → Prop where
  | done (k : ℕ) : Push81 e k (2*e,0) (2*e,-2)
  | step {k : ℕ} {w b U : P45} {R : List P45} :
      Window81 U → KAdj w U → U≠shapeQ81 → ¬close57 U b →
      replies69 U shapeQ81 b R=true →
      (∀ v∈R, -2≤v.2 → Push81 e k U v) → Push81 e (k+1) w b

theorem weakenPush81 {e : ℤ} {i j : ℕ} {w b : P45} (h : i≤j) (p : Push81 e i w b) :
    Push81 e j w b := by
  induction p generalizing j with
  | done => exact .done _
  | step on adj nq away menu next ih =>
    cases j with
    | zero => omega
    | succ j => exact .step on adj nq away menu (fun v h0 h1 => ih v h0 h1 (by omega))

def Room81 (n : ℕ) (O : P45) : Prop :=
  4≤O.1 ∧ O.1+4<n ∧ 4≤O.2 ∧ O.2+4<n

local macro "geom81" : tactic =>
  `(tactic| (simp [Room81,Window81,OnBoard,KAdj,Apart,abs_le,Prod.ext_iff,close57,
    add45,sub45,DefenseLine,shapeQ81,farK68,Across68,dec68,floors45,sideDist42] at * <;> omega))

theorem onRoom81 {n : ℕ} {O v : P45} (room : Room81 n O) (h : Window81 v) :
    OnBoard n (add45 O v) := by geom81

theorem rayMenuKeepsQueen81 {q w b : P45} {R : List P45}
    (cert : replies69 w q b R=true) {v : P45} (mem : v∈R) : v≠q := by
  have pr := of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2) v mem)
  exact fun e => pr.2.2 (by rw [e]; simp [DefenseLine])

theorem enterRoomK81 {n : ℕ} {O u w q b : P45}
    (room : Room81 n O) (on : Window81 u) (adj : KAdj w u)
    (nq : u≠q) (away : ¬close57 u b) :
    WMove n (add45 O w) (add45 O q) (add45 O b) (add45 O u) (add45 O q) := by
  refine Or.inl ⟨rfl,onRoom81 room on,?_,?_,?_,?_⟩ <;> geom81

theorem stepSlide81 {n : ℕ} {O : P45} {e : ℤ}
    (room : Room81 n O) (sgn : e= -1 ∨ e=1) :
    WMove n (add45 O (2*e,0)) (add45 O shapeQ81) (add45 O (2*e,-2))
        (add45 O (2*e,0)) (add45 O (2*e,-1)) := by
  rcases sgn with rfl|rfl
  · refine Or.inr ⟨rfl,onRoom81 room (by decide),by geom81,by geom81,(-1,-1),by decide,2,by decide,by geom81,?_⟩
    intro i lo hi h
    rcases h with h|h <;> geom81
  · refine Or.inr ⟨rfl,onRoom81 room (by decide),by geom81,by geom81,(1,-1),by decide,2,by decide,by geom81,?_⟩
    intro i lo hi h
    rcases h with h|h <;> geom81

/-- At the checking position there are exactly the two outwards
diagonal replies. The same orientation of King step excludes the
ordinary floor and ALL non-south surcharges, even for one turn. -/
theorem mouthMenu81 {n : ℕ} {O f : P45}
    (rep : BMove n (add45 O (0,2)) (add45 O shapeQ81) O f) :
    f=add45 O (-1,-1) ∨ f=add45 O (1,-1) := by
  have z : BMove n (add45 O (0,2)) (add45 O shapeQ81) (add45 O (0,0)) f := by
    simpa [add45,Prod.ext_iff] using rep
  have m := classifyLocal69 (by decide : replies69 (0,2) shapeQ81 (0,0) [(-1,-1),(1,-1)]=true) z
  simp at m
  rcases m with l|r
  · exact Or.inl (by rw [←l,addSub61])
  · exact Or.inr (by rw [←r,addSub61])

theorem oneTurnWall81 {n k : ℕ} {O : P45} {G : R45} (more : 1≤k) (s : O.2-1≤G .south) :
    ¬Mount68 n k G (add45 O (0,2)) (add45 O shapeQ81) O := by
  rintro ⟨f,r,h⟩
  have nq : f≠add45 O shapeQ81 := by
    rcases mouthMenu81 r with e|e <;> rw [e] <;> geom81
  have hold := h.resolve_left nq
  cases k with
  | zero => omega
  | succ k =>
    have replyWall {v U : P45} {R : List P45} (hf : f=add45 O v)
        (adj : KAdj (add45 O (0,2)) (add45 O U)) (ne : add45 O U≠add45 O shapeQ81)
        (apart : Apart (add45 O U) f) (cert : replies69 U shapeQ81 v R=true)
        (south : ∀ a∈R, a.2= -2) : False := by
      obtain ⟨g,rep,out⟩ := keepKing45 hold adj ne apart
      rw [hf] at rep
      have a := classifyLocal69 cert rep
      have coord := south _ a
      have nc : g≠add45 O shapeQ81 := by
        intro e
        apply rayMenuKeepsQueen81 cert a
        rw [e,subAdd61]
      have fail := keepAt45 (out.resolve_left nc) .south
      rw [←addSub61 O g] at fail
      geom81
    rcases mouthMenu81 r with e|e
    · refine replyWall (U:=(-1,1)) e (by geom81) (by geom81) (by rw [e]; geom81)
        (by decide : replies69 (-1,1) shapeQ81 (-1,-1) [(-2,-2),(-1,-2)]=true) ?_
      intro a h
      simp at h
      rcases h with rfl|rfl <;> decide
    · refine replyWall (U:=(1,1)) e (by geom81) (by geom81) (by rw [e]; geom81)
        (by decide : replies69 (1,1) shapeQ81 (1,-1) [(1,-2),(2,-2)]=true) ?_
      intro a h
      simp at h
      rcases h with rfl|rfl <;> decide

#print axioms weakenPush81
#print axioms enterRoomK81
#print axioms stepSlide81
#print axioms mouthMenu81
#print axioms oneTurnWall81
end OMA.S_oeis_a225551.SolLower81
