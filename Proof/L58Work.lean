import L57Pressure

namespace OMA.S_oeis_a225551.SolLower58
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-- Separate Black's remaining edge work and White's royal escort
work. Positive work excludes a mate on the next white turn, but
does not by itself exclude a win with the entire budget. -/
def work58 (n : ℕ) (k : ℤ) (s : Side42) (w b : P45) : ℤ :=
  sideDist42 n s b + sideDist42 n s w - 1 - k

theorem workDelta58 {n : ℕ} {k : ℤ} {s : Side42} {w q b U Q f : P45}
    (m : WMove n w q b U Q) (rep : BMove n U Q b f) :
    let p := sideDist42 n s w - sideDist42 n s U
    let d := sideDist42 n s b - sideDist42 n s f
    work58 n (k-1) s U f=work58 n k s w b+1-p-d ∧ p≤1 ∧ d≤1 := by
  dsimp only
  have wd := whiteSide42 s m
  have bd := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
  unfold work58
  exact ⟨by omega,by omega,by omega⟩

theorem queenPays58 {n : ℕ} {k : ℤ} {s : Side42} {w q b Q f : P45}
    (m : WMove n w q b w Q) (rep : BMove n w Q b f) :
    work58 n k s w b≤work58 n (k-1) s w f := by
  obtain ⟨d,_,h⟩ := workDelta58 (s:=s) (k:=k) m rep
  omega

theorem noImmediate58 {n k : ℕ} {w q b : P45} (nn : 2≤n) (time : 1≤k)
    (st : Start n w q b)
    (ok : ∀ s, Face52 n k w q b s → 0<work58 n k s w b) :
    ¬Win n 1 w q b := by
  intro last
  obtain ⟨s,a⟩ := hasFace52 nn st last
  have e := a.1.1
  have h := a.1.2
  have c := ok s (faceMono52 time a)
  unfold work58 at c
  omega

/-- Reusable induction for a work/position class. A child can
leave the class if all four faces are ruled out at the *actual*
remaining time. Readiness at just one further turn does not
supply the `closed` premise. -/
theorem workRelay58 {n : ℕ} (nn : 2≤n) (C : ℕ → P45 → P45 → P45 → Prop)
    (work : ∀ {k w q b}, C (k+1) w q b → ∀ s, Face52 n (k+1) w q b s → 0<work58 n (k+1:ℕ) s w b)
    (closed : ∀ {k w q b U Q}, Start n w q b → C (k+1) w q b → WMove n w q b U Q →
      (∃ f, BMove n U Q b f) →
      ∃ f, BMove n U Q b f ∧
        (f=Q ∨ C k U Q f ∨ (∀ s, ¬Face52 n k U Q f s)))
    {k : ℕ} {w q b : P45} (st : Start n w q b) (c : C k w q b) :
    ¬Win n k w q b := by
  induction k generalizing w q b with
  | zero => intro h; exact h.elim
  | succ k ih =>
    intro win
    obtain ⟨U,Q,m,live,all⟩ := win
    have reply : ∃ f, BMove n U Q b f := by
      by_contra! no
      have check : Attacked U Q b := live.elim id (fun ⟨f,r⟩=>(no f r).elim)
      have mate : Win n 1 w q b := ⟨U,Q,m,Or.inl check,fun f r=>(no f r).elim⟩
      exact noImmediate58 nn (by omega : 1≤k+1) st (work c) mate
    obtain ⟨f,r,pass⟩ := closed st c m reply
    obtain ⟨ne,tail⟩ := all f r
    rcases pass with cap|keep|done
    · exact ne cap
    · exact ih (stepStart st m r ne) keep tail
    · obtain ⟨s,yes⟩ := hasFace52 nn (stepStart st m r ne) tail
      exact done s yes

local macro "geo58" : tactic =>
  `(tactic| (simp [sb52,loc45,work58,sideDist42,Face52,Eligible42] at * <;> omega))

/-- Exact candidate profile of the homologous west-lane start.
The East work margin stays 18 as the width changes, but East
becomes live at r=19. The two opposite edges depend on g as well. -/
theorem westEntry58 {n g k : ℕ} {L : ℤ} (bd : (n:ℤ)=2*L+1)
    (wide : (g:ℤ)+13≤L) (clk : (k:ℤ)=2*(L-(g:ℤ))-19) :
    let w := sb52 L g (-4,0)
    let q := sb52 L g (-4,-1)
    let b := sb52 L g (-2,-2)
    work58 n k .south w b=6 ∧ work58 n k .east w b=18 ∧
    Face52 n k w q b .south ∧
    (Face52 n k w q b .east ↔ 19≤L-(g:ℤ)) ∧
    (Face52 n k w q b .west ↔ 21+2*(g:ℤ)≤L-(g:ℤ)) ∧
    (Face52 n k w q b .north ↔ 27+2*(g:ℤ)≤L-(g:ℤ)) := by
  dsimp only
  exact ⟨by geo58,by geo58,by geo58,by geo58,by geo58,by geo58⟩

#print axioms workDelta58
#print axioms workRelay58
#print axioms westEntry58
end OMA.S_oeis_a225551.SolLower58

