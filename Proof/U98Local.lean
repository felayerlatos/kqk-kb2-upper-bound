import U97RootMap
import U94Guide

namespace OMA.S_oeis_a225551.SolUpper98
open KnightRun Shared SolLower45 SolUpper94
open EdgeBridge (After near_ok neighbor_ok neighbors travel travel_ok along)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000

def board98 (t : ℕ) := 2*t-1
def at98 (t : ℕ) (p : P45) : P45 := add45 ((t:ℤ),(t:ℤ)) p

local macro "arith98" : tactic =>
  `(tactic| (simp [board98,at98,add45,box94,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

instance (q f : P45) : Decidable (DefenseLine q f) := by
  unfold DefenseLine
  infer_instance

/-- Exact replies near the centre with the white king still on the
first four squares of the a1 diagonal. No artificial side is used. -/
def menu98 (q b : P45) : List P45 :=
  (neighbors b).filter fun f => decide (f=q ∨ ¬DefenseLine q f)

theorem menuCorrect98 {t : ℕ} {s : ℤ} {q b f : P45}
    (big : 16≤t) (sk : 1≤s ∧ s≤4) (qb : box94 8 q) (bb : box94 8 b) :
    BMove (board98 t) (s,s) (at98 t q) (at98 t b) (at98 t f) ↔ f∈menu98 q b := by
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    have rel : KAdj b f := by arith98
    refine List.mem_filter.mpr ⟨(neighbor_ok).mpr ((near_ok (a:=0)).mpr (by simpa [EdgeBridge.tr] using rel)),?_⟩
    apply decide_eq_true
    by_cases e : f=q
    · exact Or.inl e
    · refine Or.inr (fun line => ?_)
      have off : at98 t f≠at98 t q := fun h=>e (shiftEq94.mp h)
      have inc : DefenseLine (at98 t q) (at98 t f) := by arith98
      exact (safe.resolve_left off) (centre_attack_leftBelow inc off (Or.inl (by arith98)))
  · intro row
    obtain ⟨nb,hinge⟩ := List.mem_filter.mp row
    have adj : KAdj b f := by simpa [EdgeBridge.tr] using (near_ok (a:=0)).mp (neighbor_ok.mp nb)
    have h : f=q ∨ ¬DefenseLine q f := of_decide_eq_true hinge
    refine ⟨by arith98,by arith98,by arith98,by arith98,?_⟩
    rcases h with rfl|no
    · exact Or.inl rfl
    · exact Or.inr (centre_not_attacked (by arith98))

theorem afterMenu98 {t k : ℕ} {s : ℤ} {q b : P45}
    (big : 16≤t) (sk : 1≤s ∧ s≤4) (qb : box94 8 q) (bb : box94 8 b)
    (live : menu98 q b≠[])
    (all : ∀ f∈menu98 q b, f≠q ∧ Win (board98 t) k (s,s) (at98 t q) (at98 t f)) :
    After (board98 t) k (s,s) (at98 t q) (at98 t b) := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ live
  refine ⟨Or.inr ⟨at98 t v,(menuCorrect98 big sk qb bb).2 hv⟩,?_⟩
  intro raw rep
  let f : P45 := (raw.1-(t:ℤ),raw.2-(t:ℤ))
  have eq : at98 t f=raw := by simp [f,at98,add45,Prod.ext_iff]
  rw [←eq] at rep ⊢
  obtain ⟨nf,won⟩ := all f ((menuCorrect98 big sk qb bb).1 rep)
  exact ⟨fun e=>nf (shiftEq94.mp e),won⟩

private theorem middle98 {q u d : P45} {k j : ℕ}
    (src : box94 8 q) (dst : box94 8 u) (di : d∈dirs)
    (eq : u=along q d k) (before : j≤k) :
    box94 8 (along q d j) := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at di
  rcases di with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [eq] at dst <;> simp [along,box94] at * <;> omega

def feasibleQ98 (q b u : P45) : Bool :=
  decide (u≠b) && travel (-20,-20) b q u

theorem queen98 {t : ℕ} {s : ℤ} {q b u : P45}
    (big : 16≤t) (sk : 1≤s ∧ s≤4)
    (src : box94 8 q) (dst : box94 8 u) (ok : feasibleQ98 q b u=true) :
    WMove (board98 t) (s,s) (at98 t q) (at98 t b) (s,s) (at98 t u) := by
  simp only [feasibleQ98,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ray : Reach (fun f=>f=((-20,-20):P45) ∨ f=b) q u := by
    simpa [EdgeBridge.tr] using (travel_ok (a:=0)).mp ok.2
  obtain ⟨d,di,k,kk,line,clear⟩ := ray
  refine Or.inr ⟨rfl,by arith98,by arith98,fun e=>ok.1 (shiftEq94.mp e),d,di,k,kk,?_,?_⟩
  · simp [at98,add45,Prod.ext_iff] at line ⊢
    omega
  · intro j hj hlt bad
    have mid := middle98 src dst di (by simpa [along] using line) (by omega : j≤k)
    rcases bad with atK|atB
    · have x := congrArg Prod.fst atK
      simp [along,box94,at98,add45] at x mid
      omega
    · apply clear j hj hlt
      right
      simp [along,at98,add45,Prod.ext_iff] at atB ⊢
      omega

theorem king98 {t : ℕ} {s : ℤ} {q b : P45} (big : 16≤t)
    (sk : 1≤s ∧ s<4) (src : box94 8 q) (bb : box94 8 b) :
    WMove (board98 t) (s,s) (at98 t q) (at98 t b) (s+1,s+1) (at98 t q) := by
  left
  arith98

/-- D4 acting on the genuine board. The oriented (Kb2,b1) pair has no
non-identity stabilizer on the boards considered here. -/
def boardMap98 (n : ℕ) (swap file rank : Bool) (p : P45) : P45 :=
  let q := if swap then p.swap else p
  (if file then (n:ℤ)-1-q.1 else q.1,if rank then (n:ℤ)-1-q.2 else q.2)

theorem noRootMirror98 {n : ℕ} (size : 5≤n) {s f r : Bool}
    (wk : boardMap98 n s f r (1,1)=(1,1))
    (wq : boardMap98 n s f r (1,0)=(1,0)) :
    s=false ∧ f=false ∧ r=false := by
  cases s <;> cases f <;> cases r <;> simp [boardMap98,Prod.swap,Prod.ext_iff] at * <;> omega

/-- The transposed queen placement can be made, but by a real extra
White tempo and a fresh Black reply, not by identifying two positions. -/
theorem mirrorQueenMove98 {t : ℕ} (size : 5≤t) {d e : ℤ}
    (near : -1≤d ∧ d≤1 ∧ -1≤e ∧ e≤1) :
    WMove (board98 t) (1,1) (1,0) (at98 t (d,e)) (1,1) (0,1) := by
  right
  exact ⟨rfl,by arith98,by decide,by arith98,(-1,1),by decide,1,by decide,by decide,
    by intro j lo hi;omega⟩

#print axioms menuCorrect98
#print axioms afterMenu98
#print axioms queen98
#print axioms king98
#print axioms noRootMirror98
#print axioms mirrorQueenMove98
end OMA.S_oeis_a225551.SolUpper98
