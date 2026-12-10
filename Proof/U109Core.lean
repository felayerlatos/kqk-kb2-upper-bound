import U99Low
import U104EarlyRoot

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper91 SolUpper94 SolUpper98 SolUpper99 SolUpper104
open EdgeBridge (After near_ok neighbor_ok neighbors travel travel_ok along)
set_option maxHeartbeats 10500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "reg109" : tactic =>
  `(tactic| (simp [board98,at98,add45,box94,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

theorem menu109 {t : ℕ} {s : ℤ} {q b f : P45}
    (big : 16≤t) (sk : 1≤s ∧ s≤5) (qb : box94 8 q) (bb : box94 8 b) :
    BMove (board98 t) (s,s) (at98 t q) (at98 t b) (at98 t f) ↔ f∈menu98 q b := by
  by_cases e : s=5
  · subst s
    exact menuAtFive99 big qb bb
  · exact menuCorrect98 big ⟨sk.1,by omega⟩ qb bb

theorem after109 {t k : ℕ} {s : ℤ} {q b : P45}
    (big : 16≤t) (sk : 1≤s ∧ s≤5) (qb : box94 8 q) (bb : box94 8 b)
    (live : menu98 q b≠[])
    (all : ∀ f∈menu98 q b, f≠q ∧ Win (board98 t) k (s,s) (at98 t q) (at98 t f)) :
    After (board98 t) k (s,s) (at98 t q) (at98 t b) := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ live
  refine ⟨Or.inr ⟨at98 t v,(menu109 big sk qb bb).2 hv⟩,?_⟩
  intro raw rep
  let f : P45 := (raw.1-(t:ℤ),raw.2-(t:ℤ))
  have eq : at98 t f=raw := by simp [f,at98,add45,Prod.ext_iff]
  rw [←eq] at rep ⊢
  obtain ⟨nf,won⟩ := all f ((menu109 big sk qb bb).1 rep)
  exact ⟨fun e=>nf (shiftEq94.mp e),won⟩

private theorem middle109 {q u d : P45} {k j : ℕ}
    (src : box94 8 q) (dst : box94 8 u) (di : d∈dirs)
    (eq : u=along q d k) (before : j≤k) :
    box94 8 (along q d j) := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at di
  rcases di with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [eq] at dst <;> simp [along,box94] at * <;> omega

def feasibleQ98 (q b u : P45) : Bool :=
  decide (u≠b) && travel (-20,-20) b q u

theorem queen109 {t : ℕ} {s : ℤ} {q b u : P45}
    (big : 16≤t) (sk : 1≤s ∧ s≤5)
    (src : box94 8 q) (dst : box94 8 u) (ok : feasibleQ98 q b u=true) :
    WMove (board98 t) (s,s) (at98 t q) (at98 t b) (s,s) (at98 t u) := by
  simp only [feasibleQ98,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ray : Reach (fun f=>f=((-20,-20):P45) ∨ f=b) q u := by
    simpa [EdgeBridge.tr] using (travel_ok (a:=0)).mp ok.2
  obtain ⟨d,di,k,kk,line,clear⟩ := ray
  refine Or.inr ⟨rfl,by reg109,by reg109,fun e=>ok.1 (shiftEq94.mp e),d,di,k,kk,?_,?_⟩
  · simp [at98,add45,Prod.ext_iff] at line ⊢
    omega
  · intro j hj hlt bad
    have mid := middle109 src dst di (by simpa [along] using line) (by omega : j≤k)
    rcases bad with atK|atB
    · have x := congrArg Prod.fst atK
      simp [along,box94,at98,add45] at x mid
      omega
    · apply clear j hj hlt
      right
      simp [along,at98,add45,Prod.ext_iff] at atB ⊢
      omega

theorem king109 {t : ℕ} {s : ℤ} {q b : P45} (big : 16≤t)
    (sk : 1≤s ∧ s<5) (src : box94 8 q) (bb : box94 8 b) :
    WMove (board98 t) (s,s) (at98 t q) (at98 t b) (s+1,s+1) (at98 t q) := by
  left
  reg109


private theorem plainFive109 {t k : ℕ} (big : 16≤t) {q : P45}
    (box : box94 8 q) (sum : q.1+q.2≤2) (low : -22≤q.1+2*q.2)
    (pay : 3*(t:ℤ)+cost98 false q-1≤(k:ℤ)) :
    After (board98 t) k (5,5) (at98 t q) (at98 t (anchor98 false q)) := by
  have big' : 31≤board98 t := by simp [board98];omega
  have p := westDescentFive99 big' k ((t:ℤ)+q.1) ((t:ℤ)+q.2)
    (by simp [board98,box94] at *;omega) (by omega) (by simp [cost98] at *;omega)
  have eq : at98 t (anchor98 false q)=((t:ℤ)+q.1-2,(t:ℤ)+q.2-1) := by
    simp [anchor98,at98,add45,Prod.ext_iff] <;> omega
  rw [eq]
  exact p

def rayWeight109 (m : Bool) (q : P45) : ℤ :=
  if m then 2*q.1+q.2 else q.1+2*q.2

theorem fiveGate109 {t k : ℕ} (big : 16≤t) {q : P45} (m : Bool)
    (box : box94 8 q) (sum : q.1+q.2≤2) (low : -22≤rayWeight109 m q)
    (pay : 3*(t:ℤ)+cost98 m q-1≤(k:ℤ)) :
    After (board98 t) k (5,5) (at98 t q) (at98 t (anchor98 m q)) := by
  cases m
  · exact plainFive109 big box sum (by simpa [rayWeight109] using low) pay
  · have a := plainFive109 (k:=k) (q:=q.swap) big
      (by simp [box94,Prod.swap] at *;omega)
      (by simp [Prod.swap];omega)
      (by simp [rayWeight109,Prod.swap] at low ⊢;omega)
      (by simp [cost98,Prod.swap] at pay ⊢;omega)
    have b := viewAfter91 .west a
    have w : view91 (board98 t) .west (5,5)=(5,5) := rfl
    have qq : view91 (board98 t) .west (at98 t q.swap)=at98 t q := by
      simp [view91,at98,add45,Prod.swap]
    have bb : view91 (board98 t) .west (at98 t (anchor98 false q.swap))=
        at98 t (anchor98 true q) := by simp [view91,at98,anchor98,add45,Prod.swap]
    simpa only [w,qq,bb] using b

/-- A genuine mount from b1, not a rotation of a left-root move. -/
theorem eastMount109 {t : ℕ} (big : 16≤t) :
    WMove (board98 t) (1,1) (1,0) (at98 t (1,-1)) (1,1) (at98 t (2,1)) := by
  right
  refine ⟨rfl,by reg109,by reg109,by reg109,(1,1),by decide,t+1,by omega,by reg109,?_⟩
  intro j lo hi off
  reg109

#print axioms menu109
#print axioms after109
#print axioms queen109
#print axioms king109
#print axioms fiveGate109
#print axioms eastMount109
end OMA.S_oeis_a225551.SolUpper109
