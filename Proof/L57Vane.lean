import L57Clock

namespace OMA.S_oeis_a225551.SolLower57
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1050000

def cell57 (q : P45) (s x y : ℤ) : P45 := (q.1+s*x,q.2+y)
def Vane57 (q : P45) (s : ℤ) (p : P45) : Prop :=
  p=cell57 q s 1 (-3) ∨ p=cell57 q s 1 (-2) ∨ p=cell57 q s 2 (-3) ∨
  p=cell57 q s 2 (-1) ∨ p=cell57 q s 3 (-2) ∨ p=cell57 q s 3 (-1)
def close57 (a w : P45) : Prop :=
  |a.1-w.1|≤1 ∧ |a.2-w.2|≤1
def spans57 (b a c : P45) : Prop :=
  ((a.1≤b.1 ∧ b.1≤c.1) ∨ (c.1≤b.1 ∧ b.1≤a.1)) ∧
  ((a.2≤b.2 ∧ b.2≤c.2) ∨ (c.2≤b.2 ∧ b.2≤a.2))

private theorem notBoth57 {b a c w : P45} (span : spans57 b a c)
    (far : ¬close57 b w) : ¬close57 a w ∨ ¬close57 c w := by
  by_cases u : close57 a w
  · right
    intro v
    apply far
    unfold spans57 at span
    unfold close57 at *
    simp only [abs_le] at *
    rcases span with ⟨h|h,i|i⟩ <;> omega
  · exact Or.inl u

private theorem legalOff57 {n : ℕ} {w q b f : P45}
    (on : OnBoard n f) (adj : KAdj b f) (far : ¬close57 f w) (off : ¬DefenseLine q f) :
    BMove n w q b f ∧ f≠q := by
  have ne : f≠w := by
    intro e
    apply far
    simp [e,close57]
  have sep : ¬KAdj f w := by
    intro a
    apply far
    simpa [close57,KAdj] using a.2
  have nq : f≠q := by intro e;apply off;subst f;simp [DefenseLine]
  exact ⟨⟨on,adj,ne,sep,Or.inr (centre_not_attacked off)⟩,nq⟩

private theorem keepPair57 {n : ℕ} {b a c w q : P45} {S : P45 → Prop}
    (span : spans57 b a c) (far : ¬close57 b w)
    (A : OnBoard n a ∧ KAdj b a ∧ ¬DefenseLine q a ∧ S a)
    (C : OnBoard n c ∧ KAdj b c ∧ ¬DefenseLine q c ∧ S c) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ S f := by
  rcases notBoth57 span far with l|r
  · obtain ⟨bl,ql⟩ := legalOff57 A.1 A.2.1 l A.2.2.1
    exact ⟨a,bl,ql,A.2.2.2⟩
  · obtain ⟨br,qr⟩ := legalOff57 C.1 C.2.1 r C.2.2.1
    exact ⟨c,br,qr,C.2.2.2⟩

local macro "geo57" : tactic =>
  `(tactic| (simp [cell57,spans57,DefenseLine,KAdj,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- A relative block of geometric neighbors can be used on
every King turn, even when White's King approaches or moves
sideways. A single reply is legal, stays off the queen rays,
and keeps the lower-rank cut. It is not a static pair. -/
theorem vaneReply57 {n : ℕ} {w q b : P45} {s : ℤ}
    (dir : s= -1 ∨ s=1)
    (lo : OnBoard n (q.1-3,q.2-3)) (hi : OnBoard n (q.1+3,q.2-1))
    (here : Vane57 q s b) (sep : ¬close57 b w) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ Vane57 q s f := by
  have edge {a c : ℤ} (hx : 1≤a ∧ a≤3) (hy : -3≤c ∧ c≤ -1) :
      OnBoard n (cell57 q s a c) := by
    rcases dir with rfl|rfl <;> geo57
  unfold Vane57 at here
  rcases here with e|e|e|e|e|e
  · rw [e] at sep ⊢
    refine keepPair57 (a:=(cell57 q s 1 (-2))) (c:=(cell57 q s 2 (-3))) (by rcases dir with rfl|rfl <;> geo57) sep
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inl rfl)⟩
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inl rfl))⟩
  · rw [e] at sep ⊢
    refine keepPair57 (a:=(cell57 q s 1 (-3))) (c:=(cell57 q s 2 (-1))) (by rcases dir with rfl|rfl <;> geo57) sep
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inl rfl⟩
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · rw [e] at sep ⊢
    refine keepPair57 (a:=(cell57 q s 1 (-3))) (c:=(cell57 q s 3 (-2))) (by rcases dir with rfl|rfl <;> geo57) sep
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inl rfl⟩
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · rw [e] at sep ⊢
    refine keepPair57 (a:=(cell57 q s 1 (-2))) (c:=(cell57 q s 3 (-1))) (by rcases dir with rfl|rfl <;> geo57) sep
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inl rfl)⟩
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · rw [e] at sep ⊢
    refine keepPair57 (a:=(cell57 q s 2 (-3))) (c:=(cell57 q s 3 (-1))) (by rcases dir with rfl|rfl <;> geo57) sep
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inl rfl))⟩
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · rw [e] at sep ⊢
    refine keepPair57 (a:=(cell57 q s 2 (-1))) (c:=(cell57 q s 3 (-2))) (by rcases dir with rfl|rfl <;> geo57) sep
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      ⟨edge (by decide) (by decide),by rcases dir with rfl|rfl <;> geo57,by rcases dir with rfl|rfl <;> geo57,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

theorem vaneRanks57 {q b : P45} {s : ℤ} (dir : s= -1 ∨ s=1) (h : Vane57 q s b) :
    q.1-3≤b.1 ∧ b.1≤q.1+3 ∧ q.2-3≤b.2 ∧ b.2≤q.2-1 := by
  unfold Vane57 at h
  rcases dir with rfl|rfl <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> geo57

theorem kingVane57 {n : ℕ} {w q b U : P45} {s : ℤ}
    (dir : s= -1 ∨ s=1)
    (lo : OnBoard n (q.1-3,q.2-3)) (hi : OnBoard n (q.1+3,q.2-1))
    (here : Vane57 q s b)
    (mv : WMove n w q b U q) (moved : U≠w) :
    ∃ f, BMove n U q b f ∧ f≠q ∧ Vane57 q s f := by
  obtain ⟨_,_,ne,sep⟩ := kingAhead53 mv moved
  apply vaneReply57 dir lo hi here
  intro c
  exact sep (by simpa [close57,KAdj,abs_sub_comm,ne] using c)

#print axioms vaneReply57
#print axioms kingVane57
end OMA.S_oeis_a225551.SolLower57

