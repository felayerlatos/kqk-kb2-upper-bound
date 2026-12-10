import L42Turn

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower38 SolLower41
open private mateEdge from L6Ledger
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geoExtra42" : tactic =>
  `(tactic| (simp [Edge,OnBoard,KAdj,Apart,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- The clock forces East at the lower seat. An actual East-advancing
white king step leaves the diagonal seat available, as long as the
queen does not hit it. Any other white move cannot meet White's clock. -/
theorem lowerSeatTight42 {n h : ℕ} {L : ℤ} {Q : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (clock : (h:ℤ)=L-3)
    (st : Start n (k1w42 L) Q (bs42 L))
    (offCore : ¬DefenseLine Q (alt42 L)) :
    ¬Win n (h+1) (k1w42 L) Q (bs42 L) := by
  intro win
  have blocked (s : Side42) (diff : s≠.east) :
      ¬Eligible42 n (h+1) (k1w42 L) (bs42 L) s := by
    cases s <;> simp [Eligible42,sideDist42] at * <;> omega
  obtain ⟨U,V,m,live,all⟩ := win
  have noEast {f : P41} (rep : BMove n U V (bs42 L) f)
      (none : ¬Eligible42 n h U f .east) : False := by
    obtain ⟨nc,tail⟩ := all f rep
    obtain ⟨s,can⟩ := hasEligible42 (by omega) (stepStart st m rep nc) tail
    by_cases eq : s=.east
    · subst s
      exact none can
    · exact blocked s eq (eligibleBack42 m rep can)
  have slow (xx : U.1≤L+1) : False := by
    by_cases more : ∃ f, BMove n U V (bs42 L) f
    · obtain ⟨f,rep⟩ := more
      exact noEast rep (by simp [Eligible42,sideDist42] <;> omega)
    · exact mateEdge st m (live.resolve_right more) more (by geoExtra42)
  rcases m with km|qm
  · have eq := km.1; subst V
    by_cases x : U.1≤L+1
    · exact slow x
    · have adj := km.2.2.1
      have clear := km.2.2.2.2.2
      have whereU : U=(L+2,L) := by geoExtra42
      have rep : BMove n U Q (bs42 L) (alt42 L) := by
        subst U
        refine ⟨by geoExtra42,by geoExtra42,by geoExtra42,by geoExtra42,?_⟩
        by_cases capture : alt42 L=Q
        · exact Or.inl capture
        · exact Or.inr (centre_not_attacked offCore)
      exact noEast rep (by simp [Eligible42,sideDist42] <;> omega)
  · have eq := qm.1; subst U
    exact slow (by simp)

/-- With an extra turn White can slide the queen one square West.
No immediate reply excludes both candidate finish sides by distance,
but the named lower reply still rules out the whole White subtree at
the decreased clock. -/
theorem prepareOne42 {n h : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (clock : (h:ℤ)=L-3) :
    WMove n (k1w42 L) (qw42 L) (alt42 L) (k1w42 L) (L+1,0) ∧
    (∀ f, BMove n (k1w42 L) (L+1,0) (alt42 L) f →
        Eligible42 n (h+1) (k1w42 L) f .east ∨
        Eligible42 n (h+1) (k1w42 L) f .north) ∧
    BMove n (k1w42 L) (L+1,0) (alt42 L) (bs42 L) ∧
    ¬Win n (h+1) (k1w42 L) (L+1,0) (bs42 L) := by
  have st : Start n (k1w42 L) (qw42 L) (alt42 L) :=
    ⟨by geoExtra42,by geoExtra42,by geoExtra42,by geoExtra42,by geoExtra42,
      by geoExtra42,by geoExtra42,centre_not_attacked (by geoExtra42)⟩
  have mv : WMove n (k1w42 L) (qw42 L) (alt42 L) (k1w42 L) (L+1,0) := by
    refine Or.inr ⟨rfl,by geoExtra42,by geoExtra42,by geoExtra42,(-1,0),by decide,
      1,by omega,?_,?_⟩
    · simp [Prod.ext_iff] <;> omega
    · intro i lo hi _
      omega
  have rep : BMove n (k1w42 L) (L+1,0) (alt42 L) (bs42 L) :=
    ⟨by geoExtra42,by geoExtra42,by geoExtra42,by geoExtra42,
      Or.inr (centre_not_attacked (by geoExtra42))⟩
  refine ⟨mv,?_,rep,lowerSeatTight42 board big clock (stepStart st mv rep (by geoExtra42))
       (by geoExtra42)⟩
  intro f next
  have adj := next.2.1
  have bound : L+2≤f.1 ∧ L+2≤f.2 := by
    simp [KAdj,abs_le] at adj
    omega
  have space : f.1≠L+2 ∨ f.2≠L+2 := by
    by_contra same
    push_neg at same
    have ds : f = (L+2,L+2) := Prod.ext same.1 same.2
    exact next.2.2.2.1 (by rw [ds]; geoExtra42)
  rcases space with hi|hi
  · exact Or.inl (by simp [Eligible42,sideDist42] <;> omega)
  · exact Or.inr (by simp [Eligible42,sideDist42] <;> omega)

#check prepareOne42
#print axioms lowerSeatTight42
#print axioms prepareOne42
end OMA.S_oeis_a225551.SolLower42
