import L42Root

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower38 SolLower41
open private mateEdge from L6Ledger
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geom42" : tactic =>
  `(tactic| (simp [Edge,OnBoard,KAdj,Apart,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

abbrev cw42 (L : ℤ) : P41 := (L,L)
abbrev qw42 (L : ℤ) : P41 := (L+2,0)
abbrev k1w42 (L : ℤ) : P41 := (L+1,L+1)
abbrev k2w42 (L : ℤ) : P41 := (L+2,L+2)
abbrev bs42 (L : ℤ) : P41 := (L+3,L+2)
abbrev old42 (L : ℤ) : P41 := (L+4,L+2)
abbrev alt42 (L : ℤ) : P41 := (L+3,L+3)

private theorem applyQuietQueen42 {n : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) :
    WMove n (cw42 L) (2,0) (outer38 L) (cw42 L) (qw42 L) := by
  refine Or.inr ⟨rfl,by geom42,by geom42,by geom42,(1,0),by decide,
    L.toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff] <;> omega
  · intro i lo hi block
    simp [Prod.ext_iff] at block
    omega

theorem diagonalDenied42 {n : ℕ} {L : ℤ} :
    ¬WMove n (k1w42 L) (qw42 L) (alt42 L) (k2w42 L) (qw42 L) := by
  intro m
  rcases m with km|qm
  · exact km.2.2.2.2.2 (by geom42)
  · have eq := qm.1
    simp [Prod.ext_iff] at eq <;> omega

/-- These are two branches of the very same quiet contact. On the
first one the new excess is obtained with two fully forward King
steps for BOTH high edges. On the other branch Black has blocked
that exact double-progress move before seeing it. -/
theorem quietBranches42 {n : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) :
    Before42 n 0 (cw42 L) (2,0) (outer38 L) 2 1 0 false (k2w42 L) (qw42 L) (L+4,L+3) ∧
    Before42 n 0 (cw42 L) (2,0) (outer38 L) 1 1 0 false (k1w42 L) (qw42 L) (alt42 L) ∧
    sideDist42 n .east (cw42 L)-sideDist42 n .east (k2w42 L)=2 ∧
    sideDist42 n .north (cw42 L)-sideDist42 n .north (k2w42 L)=2 := by
  have bm : BMove n (cw42 L) (qw42 L) (outer38 L) (bs42 L) :=
    ⟨by geom42,by geom42,by geom42,by geom42,Or.inr (centre_not_attacked (by geom42))⟩
  have seed : Before42 n 0 (cw42 L) (2,0) (outer38 L) 0 1 0 true (cw42 L) (qw42 L) (bs42 L) :=
    Before42.nil.queen (by decide) (applyQuietQueen42 board big) (by geom42) bm (by geom42)
  have km : WMove n (cw42 L) (qw42 L) (bs42 L) (k1w42 L) (qw42 L) :=
    Or.inl ⟨rfl,by geom42,by geom42,by geom42,by geom42,by geom42⟩
  have original : BMove n (k1w42 L) (qw42 L) (bs42 L) (old42 L) :=
    ⟨by geom42,by geom42,by geom42,by geom42,Or.inr (centre_not_attacked (by geom42))⟩
  have different : BMove n (k1w42 L) (qw42 L) (bs42 L) (alt42 L) :=
    ⟨by geom42,by geom42,by geom42,by geom42,Or.inr (centre_not_attacked (by geom42))⟩
  have kept : Before42 n 0 (cw42 L) (2,0) (outer38 L) 1 1 0 false
      (k1w42 L) (qw42 L) (old42 L) :=
    seed.king (by decide) km original (by geom42)
  have k2 : WMove n (k1w42 L) (qw42 L) (old42 L) (k2w42 L) (qw42 L) :=
    Or.inl ⟨rfl,by geom42,by geom42,by geom42,by geom42,by geom42⟩
  have f2 : BMove n (k2w42 L) (qw42 L) (old42 L) (L+4,L+3) :=
    ⟨by geom42,by geom42,by geom42,by geom42,Or.inr (centre_not_attacked (by geom42))⟩
  exact ⟨kept.king (by decide) k2 f2 (by geom42),seed.king (by decide) km different (by geom42),
    by simp [sideDist42] <;> omega,by simp [sideDist42] <;> omega⟩

/-- The true root prefix of the diagnostic is the already proved Qc1
quiet contact, not a translated table with artificial edges. -/
theorem quietEntry42 (L : ℕ) (large : 6≤L) (even : L%2=0) :
    WMove (2*L+1) (0,0) (1,0) (orig38 (L:ℤ)) (0,0) (2,0) ∧
    BMove (2*L+1) (0,0) (2,0) (orig38 (L:ℤ)) (outer38 (L:ℤ)) ∧
    RootLine38 (2*L+1) (0,0) (2,0) (outer38 (L:ℤ)) L 0 (cw42 (L:ℤ)) (2,0) (outer38 (L:ℤ)) ∧
    ¬modeWide38 (L:ℤ) 4 (cw42 (L:ℤ)) (outer38 (L:ℤ)) := by
  have eq : ((2*L+1:ℕ):ℤ)=2*(L:ℤ)+1 := by omega
  have h := quietFirstContact38 L (by omega)
  exact ⟨qc1Legal38 eq (by omega),outerReply38 eq (by omega) (by decide) (by decide),
    by simpa [toggle38,even] using h.2.1,by simpa [toggle38,even] using h.2.2.1⟩

/-- Tight two-edge clock for the alternate diagonal black response.
The sole move advancing both candidate edges is illegal. On an
advance to just one edge, choose an actual black reply to close it;
on a Queen move or any other move both already fail on White time. -/
theorem alternateTight42 {n h : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (clock : (h:ℤ)=L-3) :
    ¬Win n (h+1) (k1w42 L) (qw42 L) (alt42 L) := by
  intro win
  have st : Start n (k1w42 L) (qw42 L) (alt42 L) :=
    ⟨by geom42,by geom42,by geom42,by geom42,by geom42,by geom42,by geom42,
     centre_not_attacked (by geom42)⟩
  obtain ⟨U,Q,m,live,all⟩ := win
  have noAdvance (xx : U.1≤L+1) (yy : U.2≤L+1) (lx : L≤U.1) (ly : L≤U.2) : False := by
    by_cases more : ∃ f, BMove n U Q (alt42 L) f
    · obtain ⟨f,rep⟩ := more
      obtain ⟨nc,tail⟩ := all f rep
      obtain ⟨side,can⟩ := hasEligible42 (by omega) (stepStart st m rep nc) tail
      cases side <;> simp [Eligible42,sideDist42] at can <;> omega
    · exact mateEdge st m (live.resolve_right more) more (by geom42)
  rcases m with km|qm
  · have eq := km.1; subst Q
    have adj := km.2.2.1
    have bound : L≤U.1 ∧ U.1≤L+2 ∧ L≤U.2 ∧ U.2≤L+2 := by geom42
    have noc := km.2.2.2.2.2
    have turn : U.1≠L+2 ∨ U.2≠L+2 := by geom42
    by_cases east : U.1=L+2
    · have flatY : U.2≤L+1 := by omega
      have rep : BMove n U (qw42 L) (alt42 L) (L+3,L+4) :=
        ⟨by geom42,by geom42,by geom42,by geom42,Or.inr (centre_not_attacked (by geom42))⟩
      obtain ⟨nc,tail⟩ := all _ rep
      obtain ⟨side,can⟩ := hasEligible42 (by omega) (stepStart st (Or.inl km) rep nc) tail
      cases side <;> simp [Eligible42,sideDist42] at can <;> omega
    by_cases north : U.2=L+2
    · have flatX : U.1≤L+1 := by omega
      have rep : BMove n U (qw42 L) (alt42 L) (L+4,L+3) :=
        ⟨by geom42,by geom42,by geom42,by geom42,Or.inr (centre_not_attacked (by geom42))⟩
      obtain ⟨nc,tail⟩ := all _ rep
      obtain ⟨side,can⟩ := hasEligible42 (by omega) (stepStart st (Or.inl km) rep nc) tail
      cases side <;> simp [Eligible42,sideDist42] at can <;> omega
    · exact noAdvance (by omega) (by omega) (by omega) (by omega)
  · have eq := qm.1; subst U
    exact noAdvance (by simp) (by simp) (by simp) (by simp)

#check alternateTight42
#print axioms quietBranches42
#print axioms quietEntry42
#print axioms diagonalDenied42
#print axioms alternateTight42
end OMA.S_oeis_a225551.SolLower42
