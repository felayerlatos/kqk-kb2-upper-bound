module
public import L11Stripe
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A reset with more structure than an arbitrary Fence. The two
    seats stay on the same column or below the height-six cut. -/
structure Aligned (s : ℕ) (q b a : P) : Prop where
  deepB : Edge (N s) ((s:ℤ)-1) b
  deepA : Edge (N s) ((s:ℤ)-1) a
  freeB : ¬DefenseLine q b
  freeA : ¬DefenseLine q a
  adjacent : KAdj b a
  bandB : (s:ℤ)-1≤b.1 ∧ b.1≤(s:ℤ) ∧ (s:ℤ)≤b.2
  bandA : (s:ℤ)-1≤a.1 ∧ a.1≤(s:ℤ) ∧ (s:ℤ)≤a.2
  shape : b.1=a.1 ∨ (b.2≤(s:ℤ)+6 ∧ a.2≤(s:ℤ)+6)

def rowPlace (s : ℕ) (k : ℤ) (p : P) : P := place s (p.1,k+p.2)

local macro "geo" : tactic =>
  `(tactic| (simp [rowPlace,tr,N,DefenseLine,Edge,OnBoard,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

private theorem movedOff {s : ℕ} {k : ℤ} {p a : P} (h : ¬DefenseLine p a) :
    ¬DefenseLine (rowPlace s k p) (rowPlace s k a) := by
  intro e
  simp [rowPlace,DefenseLine,tr] at e
  unfold DefenseLine at h
  omega

private theorem fromStripe {s : ℕ} {k c : ℤ} {w p : P} (big : 1≤s)
    (r : ShortRow k) (line : c=(-1) ∨ c=0)
    (away : (s:ℤ)+2≤w.1) (choice : Stripe p c) :
    ∃ f a, BMove (N s) w (rowPlace s k p) (place s (0,k)) f ∧
      Aligned s (rowPlace s k p) f a := by
  unfold ShortRow at r
  obtain ⟨y,yl,yh,A,B⟩ := choice
  have fOff := movedOff (s:=s) (k:=k) A
  have aOff := movedOff (s:=s) (k:=k) B
  by_cases takeLower : y=(-1) ∨ y=1
  · refine ⟨rowPlace s k (c,y),rowPlace s k (c,y+1),
      replyOffRay (by geo) (by geo) (by geo) fOff,
      ⟨by geo,by geo,fOff,aOff,by geo,by geo,by geo,Or.inl rfl⟩⟩
  · refine ⟨rowPlace s k (c,y+1),rowPlace s k (c,y),
      replyOffRay (by geo) (by geo) (by geo) aOff,
      ⟨by geo,by geo,aOff,fOff,by geo,by geo,by geo,Or.inl rfl⟩⟩

/-- All new queen placements, from any lower old seat. No geometric
    restrictions on the queen's former ray and no finite-board search.
    The two non-capture spoilers use a low mixed pair. -/
theorem lowSeatReset {s : ℕ} {k : ℤ} {w q Q : P}
    (big : 1≤s) (rows : ShortRow k) (away : (s:ℤ)+2≤w.1)
    (st : Start (N s) w q (place s (0,k)))
    (mv : WMove (N s) w q (place s (0,k)) w Q) :
    ∃ f, BMove (N s) w Q (place s (0,k)) f ∧
      (f=Q ∨ ∃ a, Aligned s Q f a) := by
  have nq := (afterPlacement st mv).2.2.2.1
  have coord : ∃ p, Q=rowPlace s k p :=
    ⟨(Q.1-(s:ℤ),Q.2-(s:ℤ)-k),by geo⟩
  obtain ⟨p,rfl⟩ := coord
  rcases twoColumns p with L|R|rfl|rfl|rfl|rfl
  · obtain ⟨f,a,v,t⟩ := fromStripe big rows (Or.inl rfl) away L
    exact ⟨f,v,Or.inr ⟨a,t⟩⟩
  · obtain ⟨f,a,v,t⟩ := fromStripe big rows (Or.inr rfl) away R
    exact ⟨f,v,Or.inr ⟨a,t⟩⟩
  · unfold ShortRow at rows
    refine ⟨place s (0,k-1),replyOffRay (by geo) (by geo) (by geo) (by geo),
      Or.inr ⟨place s (-1,k-2),?_⟩⟩
    exact ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,Or.inr ⟨by geo,by geo⟩⟩
  · unfold ShortRow at rows
    exact ⟨_,⟨by geo,by geo,by geo,by geo,Or.inl rfl⟩,Or.inl rfl⟩
  · exact (nq (by geo)).elim
  · unfold ShortRow at rows
    refine ⟨place s (-1,k-1),replyOffRay (by geo) (by geo) (by geo) (by geo),
      Or.inr ⟨place s (0,k-2),?_⟩⟩
    exact ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,Or.inr ⟨by geo,by geo⟩⟩

#print axioms lowSeatReset
end OMA.S_oeis_a225551.SolLower11
