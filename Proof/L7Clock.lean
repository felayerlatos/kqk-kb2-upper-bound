module
public import L6Final
public import L6Cases
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower7
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

abbrev rootW : P4 := (0,0)
abbrev rootQ : P4 := (1,0)
abbrev rootB (s : ℤ) : P4 := tr s 5 5
abbrev diag (j : ℕ) : P4 := ((j:ℤ),(j:ℤ))

theorem diagonalRootStart (s : ℕ) : Start (2*s+9) rootW rootQ (rootB s) :=
  ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked (by geo)⟩

/-- Legal played prefix, with no assertion about who selected White's
    moves. In particular it cannot alone shorten an arbitrary Win. -/
inductive Played (n : ℕ) : ℕ → P4 → P4 → P4 → P4 → P4 → P4 → Prop
  | nil (w q b : P4) : Played n 0 w q b w q b
  | step {l w q b W Q f u v g} :
      WMove n w q b W Q → BMove n W Q b f → f≠Q →
      Played n l W Q f u v g → Played n (l+1) w q b u v g

theorem playedJoin {n k l : ℕ} {w q b W Q F a p v : P4}
    (x : Played n k w q b W Q F) (y : Played n l W Q F a p v) :
    Played n (k+l) w q b a p v := by
  induction x with
  | nil => simpa using y
  | step m r cap rest ih =>
    have h := Played.step m r cap (ih y)
    rwa [Nat.add_right_comm] at h

theorem playedStart {n k : ℕ} {w q b W Q F : P4}
    (p : Played n k w q b W Q F) (st : Start n w q b) : Start n W Q F := by
  induction p with
  | nil => exact st
  | step m r cap _ ih => exact ih (stepStart st m r cap)

theorem playedCounts {n l : ℕ} {w q b W Q F : P4} (p : Played n l w q b W Q F) :
    ∃ J Z : ℕ, J+Z=l ∧ W.1≤w.1+(J:ℤ) ∧ W.2≤w.2+(J:ℤ) ∧ (Z=0 → Q=q) := by
  induction p with
  | nil => exact ⟨0,0,rfl,by simp,by simp,fun _ => rfl⟩
  | step m r cap trail ih =>
    obtain ⟨J,Z,time,x,y,steady⟩ := ih
    rcases m with ⟨eq,_,adj,_⟩|⟨eq,_⟩
    · simp [KAdj,abs_le] at adj
      exact ⟨J+1,Z,by omega,by omega,by omega,fun e => (steady e).trans eq⟩
    · simp [eq] at x y
      exact ⟨J,Z+1,by omega,x,y,by omega⟩

theorem entryQueenDistinct (s : ℕ) : checkQ s≠rootQ := by
  simp [tr,Prod.ext_iff] <;> omega

/-- The universal geometric floor is h+1, not h+2. -/
theorem arrivalNeeds {s l : ℕ} {f : P4}
    (p : Played (2*s+9) l rootW rootQ (rootB s) (center s) (checkQ s) f) :
    s+5≤l := by
  obtain ⟨J,Z,time,x,y,q⟩ := playedCounts p
  have queen : 1≤Z := by by_contra h; exact entryQueenDistinct s (q (by omega))
  dsimp [tr,rootW] at x
  omega

def Departure (s j : ℕ) (W Q : P4) : Prop :=
  (Q=rootQ ∧ (W.1≤(j:ℤ) ∨ W.2≤(j:ℤ))) ∨
  (W=diag j ∧ Q≠rootQ ∧ Q≠checkQ s)

/-- Either one king coordinate did not advance, or the first queen
    did not end at the required queen square. Then every later real
    arrival has spent an extra turn, independent of Black's reply. -/
theorem departureClock {s j l : ℕ} {W Q f B : P4} (d : Departure s j W Q)
    (p : Played (2*s+9) l W Q f (center s) (checkQ s) B) :
    s+6≤j+1+l := by
  obtain ⟨J,Z,len,x,y,q⟩ := playedCounts p
  dsimp [tr] at x y
  rcases d with ⟨eq,h|h⟩|⟨eq,_,ne⟩
  · have fee : 1≤Z := by by_contra c; exact entryQueenDistinct s ((q (by omega)).trans eq)
    omega
  · have fee : 1≤Z := by by_contra c; exact entryQueenDistinct s ((q (by omega)).trans eq)
    omega
  · rw [eq] at x
    dsimp [diag] at x
    have fee : 1≤Z := by by_contra c; exact ne (q (by omega)).symm
    omega

def savedSetup (s : ℕ) : ℕ := if s=0 then 0 else 1

/-- Unrounded comparison. The first term is the bound at the old
    diagonal root, the second from the old winning diameter witness. -/
theorem constants (s : ℕ) :
    2*((s:ℤ)+5+savedSetup s)+(3*(s:ℤ)+8)=5*(s:ℤ)+18+2*savedSetup s ∧
      5*((s:ℤ)+4)-11=5*(s:ℤ)+9 ∧ 5*((s:ℤ)+4)-16=5*(s:ℤ)+4 := by
  omega

/-- What one can actually add if this winning continuation has been
    reached on the same selected branch, and r of its root budget is spent. -/
theorem rootAtEntry {s T r k : ℕ} {i : ℤ} (reset : OddResetAt s)
    (lo : 2≤i) (hi : i≤4) (budget : r+k≤T)
    (st : Start (2*s+9) (center s) (checkQ s) (tr s i 6))
    (tail : Win (2*s+9) k (center s) (checkQ s) (tr s i 6)) :
    2*(r:ℤ)+3*(s:ℤ)+8≤2*(T:ℤ) := by
  have lower := centralBudget reset lo hi st tail
  omega

/-- A bare played entry plus its own winning suffix pays exactly the
    weaker geometric target. The rail has to earn the additional turn. -/
theorem bareEntryBudget {s T r k : ℕ} {i : ℤ} (reset : OddResetAt s)
    (lo : 2≤i) (hi : i≤4) (budget : r+k≤T)
    (p : Played (2*s+9) r rootW rootQ (rootB s) (center s) (checkQ s) (tr s i 6))
    (tail : Win (2*s+9) k (center s) (checkQ s) (tr s i 6)) :
    5*(s:ℤ)+18≤2*(T:ℤ) := by
  have elapsed := arrivalNeeds p
  have bound := rootAtEntry reset lo hi budget (playedStart p (diagonalRootStart s)) tail
  omega

#print axioms playedCounts
#print axioms arrivalNeeds
#print axioms departureClock
#print axioms constants
#print axioms rootAtEntry
#print axioms bareEntryBudget
end OMA.S_oeis_a225551.SolLower7
