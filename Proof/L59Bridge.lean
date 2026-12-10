import L59Two

namespace OMA.S_oeis_a225551.SolLower59
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57 SolLower58
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1050000

/-- A terminal exit is intentionally indexed by its real
remaining clock. A missing ray at one turn does not supply
a two-turn exit. -/
inductive RayCut59 (n : ℕ) : ℕ → P45 → P45 → P45 → Prop
  | skew {x s : ℤ} {q : P45} :
      3≤n → 2≤x → x+2<(n:ℤ) → (s= -1 ∨ s=1) →
      (¬Reach (fun p=>p=(x+s,2) ∨ p=(x,0)) q (x,1)) →
      (¬Reach (fun p=>p=(x+s,2) ∨ p=(x,0)) q (x-2*s,0)) →
      RayCut59 n 1 (x+s,2) q (x,0)
  | fork {x : ℤ} :
      4≤n → 3≤x → x+2<(n:ℤ) →
      RayCut59 n 2 (x-1,3) (x-2,3) (x,0)

theorem rayCutSound59 {n k : ℕ} {w q b : P45} (st : Start n w q b)
    (h : RayCut59 n k w q b) : ¬Win n k w q b := by
  cases h with
  | skew nroom wroom eroom sg a c => exact southNoRoute59 nroom wroom eroom sg st a c
  | fork nroom wroom eroom => exact southTwoFork59 nroom wroom eroom st

/-- Same-branch integration of the new terminal tests with
lower58's work invariant. An actual successor may use them
without preserving a positive scalar work margin. This does
not assert that the existing outer-seat certificate reaches
such a successor. -/
theorem workRayRelay59 {n : ℕ} (nn : 2≤n) (C : ℕ → P45 → P45 → P45 → Prop)
    (work : ∀ {k w q b}, C (k+1) w q b → ∀ s, Face52 n (k+1) w q b s → 0<work58 n (k+1:ℕ) s w b)
    (closed : ∀ {k w q b U Q}, Start n w q b → C (k+1) w q b → WMove n w q b U Q →
      (∃ f, BMove n U Q b f) →
      ∃ f, BMove n U Q b f ∧
        (f=Q ∨ C k U Q f ∨ (∀ s, ¬Face52 n k U Q f s) ∨ RayCut59 n k U Q f))
    {k : ℕ} {w q b : P45} (st : Start n w q b) (c : C k w q b) :
    ¬Win n k w q b := by
  induction k generalizing w q b with
  | zero => intro h; exact h.elim
  | succ k ih =>
    intro win
    obtain ⟨U,Q,m,live,all⟩ := win
    have room : ∃ f, BMove n U Q b f := by
      by_contra! none
      have ck : Attacked U Q b := live.elim id (fun ⟨f,r⟩=>(none f r).elim)
      have mate : Win n 1 w q b := ⟨U,Q,m,Or.inl ck,fun f r=>(none f r).elim⟩
      exact noImmediate58 nn (by omega : 1≤k+1) st (work c) mate
    obtain ⟨f,r,pass⟩ := closed st c m room
    obtain ⟨ne,tail⟩ := all f r
    have child := stepStart st m r ne
    rcases pass with cap|keep|done|ray
    · exact ne cap
    · exact ih child keep tail
    · obtain ⟨s,a⟩ := hasFace52 nn child tail
      exact done s a
    · exact rayCutSound59 child ray tail

/-- Explains why the actual 41-board floor-six certificate
has no live modes at clocks one or two, independent of how
its Black choices were enumerated. -/
theorem floorPastClock59 {n k : ℕ} {a : Side42} {w q b : P45} {M : ℤ}
    (f : Face52 n k w q b a) (h : M≤work58 n k a w b) :
    M+1≤(k:ℤ) := by
  have hd := f.1.1
  have hw := f.1.2
  unfold work58 at h
  omega

#print axioms rayCutSound59
#print axioms workRayRelay59
#print axioms floorPastClock59
end OMA.S_oeis_a225551.SolLower59
