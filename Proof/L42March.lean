import L42Extra

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower38 SolLower41
open private applyQuietQueen42 from L42Turn
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geoLong42" : tactic =>
  `(tactic| (simp [Edge,OnBoard,KAdj,Apart,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

abbrev marchW42 (L j : ℤ) : P41 := (L+j,L+j)
abbrev marchB42 (L j : ℤ) : P41 := (L+j+3,L+j+1)

private theorem marchPrefix42 {n H j : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (atLeast : 1≤j) (cap : j≤H+2) (fits : (j:ℤ)+4≤L) :
    Before42 n H (cw42 L) (2,0) (outer38 L) j 1 0 false
      (marchW42 L (j:ℤ)) (qw42 L) (marchB42 L (j:ℤ)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases first : j=0
    · subst j
      have mv := applyQuietQueen42 board big
      have rep : BMove n (cw42 L) (qw42 L) (outer38 L) (bs42 L) :=
        ⟨by geoLong42,by geoLong42,by geoLong42,by geoLong42,
          Or.inr (centre_not_attacked (by geoLong42))⟩
      have start : Before42 n H (cw42 L) (2,0) (outer38 L) 0 1 0 true
          (cw42 L) (qw42 L) (bs42 L) :=
        Before42.nil.queen (by omega) mv (by geoLong42) rep (by geoLong42)
      have king : WMove n (cw42 L) (qw42 L) (bs42 L)
          (marchW42 L 1) (qw42 L) :=
        Or.inl ⟨rfl,by geoLong42,by geoLong42,by geoLong42,by geoLong42,by geoLong42⟩
      have r : BMove n (marchW42 L 1) (qw42 L) (bs42 L) (marchB42 L 1) :=
        ⟨by geoLong42,by geoLong42,by geoLong42,by geoLong42,
          Or.inr (centre_not_attacked (by geoLong42))⟩
      exact start.king (by omega) king r (by geoLong42)
    · have old := ih (by omega) (by omega) (by omega)
      have king : WMove n (marchW42 L (j:ℤ)) (qw42 L) (marchB42 L (j:ℤ))
          (marchW42 L ((j+1:ℕ):ℤ)) (qw42 L) :=
        Or.inl ⟨rfl,by geoLong42,by geoLong42,by geoLong42,by geoLong42,by geoLong42⟩
      have r : BMove n (marchW42 L ((j+1:ℕ):ℤ)) (qw42 L)
          (marchB42 L (j:ℤ)) (marchB42 L ((j+1:ℕ):ℤ)) :=
        ⟨by geoLong42,by geoLong42,by geoLong42,by geoLong42,
          Or.inr (centre_not_attacked (by geoLong42))⟩
      exact old.king (by omega) king r (by geoLong42)

/-- Even with nonconstant allowance H, an actual first excess can
have zero East/North king loss. Both forward sides remain eligible
at the displayed range of clocks. This is a feasible line, not a
strategy forcing the defender to follow it, nor a short Win. -/
theorem marchExcess42 {n H k : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (room : (H:ℤ)+6≤L)
    (clock : L-((H+2:ℕ):ℤ)≤(k:ℤ)) :
    let j := ((H+2:ℕ):ℤ)
    let w := marchW42 L j
    let b := marchB42 L j
    Before42 n H (cw42 L) (2,0) (outer38 L) (H+2) 1 0 false w (qw42 L) b ∧
    Eligible42 n k w b .east ∧ Eligible42 n k w b .north ∧
    sideDist42 n .east (cw42 L)-sideDist42 n .east w=j ∧
    sideDist42 n .north (cw42 L)-sideDist42 n .north w=j ∧
    Edge n (L-j-3) b ∧ (∀ d, Edge n d b → d≤L-j-3) ∧
    ∀ x, Approach42 n k (L-j+x) w b → x≤0 := by
  dsimp
  have path := marchPrefix42 (H:=H) (j:=H+2) board (by omega) (by omega) (by omega)
    (by omega)
  have east : Eligible42 n k (marchW42 L ((H:ℤ)+2)) (marchB42 L ((H:ℤ)+2)) .east := by
    simp [Eligible42,sideDist42] <;> omega
  refine ⟨by simpa using path, east, by simp [Eligible42,sideDist42] <;> omega,
    by simp [sideDist42], by simp [sideDist42], by geoLong42,?_,?_⟩
  · intro d deep
    geoLong42
  · intro x ap
    have e := ap .east east
    simp [sideDist42] at e <;> omega

#check marchExcess42
#print axioms marchExcess42
end OMA.S_oeis_a225551.SolLower42
