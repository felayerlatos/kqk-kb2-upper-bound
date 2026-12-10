import NearWestEntry
import U100Parallel

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun Shared SolUpper100 SolUpper103 SolUpper110 SolUpper112
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000

/-- Black is south and west of the Queen, not on the diagonal. The
west edge of the strip is the true board edge; the east boundary is a
real queen ray, so Black may be adjacent to it but cannot step through. -/
def stripNW (q b : P) : Prop :=
  b.1<q.1 ∧ q.2<b.2 ∧ q.1-b.1≠b.2-q.2

theorem stripNotAdjNW {q b : P} (s : stripNW q b) : ¬KAdj b q := by
  simp only [stripNW] at s
  simp only [KAdj,abs_le]
  omega

/-- A south step is available unless it lands on the diagonal. In that
case the south-east step is available and stays west of the queen file. -/
theorem stripLiveNW {n : ℕ} {w q b : P} (on : OnBoard n b)
    (qon : OnBoard n q) (left : b.1<q.1) (above : q.2<b.2)
    (endY : b.2+1<n) (king : b.2+3≤w.2) :
    ∃ f, BMove n w q b f := by
  by_cases bad : q.1-b.1 = b.2+1-q.2
  · refine ⟨(b.1+1,b.2+1),?_,?_,?_,?_,Or.inr ?_⟩
    · simp only [OnBoard] at on qon ⊢;omega
    · simp [KAdj,abs_le,Prod.ext_iff]
    · simp [Prod.ext_iff];omega
    · simp [KAdj,abs_le];omega
    · apply centre_not_attacked
      simp [DefenseLine];omega
  · refine ⟨(b.1,b.2+1),?_,?_,?_,?_,Or.inr ?_⟩
    · simp only [OnBoard] at on ⊢;omega
    · simp [KAdj,abs_le,Prod.ext_iff]
    · simp [Prod.ext_iff];omega
    · simp [KAdj,abs_le];omega
    · apply centre_not_attacked
      simp [DefenseLine];omega

theorem stripBlackNW {n : ℕ} {w q b f : P} (left : b.1<q.1)
    (above : q.2<b.2) (king : b.2+2≤w.2) (noCap : ¬KAdj b q)
    (reply : BMove n w q b f) : f≠q ∧ stripNW q f := by
  obtain ⟨on,close,_,_,ok⟩ := reply
  have ne : f≠q := by
    intro e;subst f;exact noCap close
  have notLine : ¬DefenseLine q f := by
    intro ray
    have wy : q.2<w.2 ∧ f.2<w.2 := by
      simp only [KAdj,abs_le] at close
      omega
    exact (ok.resolve_left ne) (defense_attack_box ray ne (Or.inr wy))
  refine ⟨ne,?_⟩
  simp only [KAdj,abs_le] at close
  simp only [DefenseLine,not_or] at notLine
  simp only [stripNW]
  omega

theorem pressWideNW {i x : ℤ} (hx : |i-x|≤3) :
    |i-pressFile100 i x|≤1 ∧ min i x≤pressFile100 i x ∧
    pressFile100 i x≤max i x ∧ |pressFile100 i x-x|≤2 := by
  simp only [abs_le] at hx ⊢
  simp [pressFile100,min_def,max_def]
  repeat split
  all_goals omega

/-- Until the king's rank gap is at most six it can safely move
one rank closer. Its horizontal chase maintains width-three contact.
The black rank may stay, climb, or retreat; the number of remaining king
steps is bounded by the king's distance to a fixed rank, not by typical
black behavior. No new turn is added when the docking condition is met. -/
theorem walkStripNW {n K : ℕ} (q : P) (H : ℤ) (dock : ∀ w b : P,
      OnBoard n w → OnBoard n q → OnBoard n b → stripNW q b →
      w.2≤H →
      |w.1-b.1|≤3 → 5≤w.2-b.2 → w.2-b.2≤6 → Win n K w q b) :
    ∀ L : ℕ, ∀ {w b : P},
      OnBoard n w → OnBoard n q → OnBoard n b → stripNW q b →
      w.2≤H →
      |w.1-b.1|≤3 → 5≤w.2-b.2 →
      w.2≤q.2+7+(L:ℤ) → Win n (K+L) w q b := by
  intro L
  induction L with
  | zero =>
    intro w b wo qo bo strip ceiling hx gap budget
    have high : w.2-b.2≤6 := by simp only [stripNW] at strip;omega
    simpa using dock w b wo qo bo strip ceiling hx gap high
  | succ L ih =>
    intro w b wo qo bo strip ceiling hx gap budget
    by_cases finish : w.2-b.2≤6
    · exact liftBudget (dock w b wo qo bo strip ceiling hx gap finish) (by omega)
    let i := pressFile100 w.1 b.1
    let u : P := (i,w.2-1)
    have dc := pressWideNW hx
    change |w.1-i|≤1 ∧ min w.1 b.1≤i ∧ i≤max w.1 b.1 ∧ |i-b.1|≤2 at dc
    have low : 0≤min w.1 b.1 := le_min wo.1 bo.1
    have high : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
    have U : OnBoard n u := by
      simp only [u,OnBoard,Prod.fst,Prod.snd]
      have a := bo.2.2.1
      have b0 := wo.2.2.2
      omega
    have side := strip
    simp only [stripNW] at side
    have m : WMove n w q b u q := by
      left
      simp [u,U,KAdj,abs_le,Prod.ext_iff]
      simp only [abs_le] at dc
      omega
    refine ⟨_,_,m,Or.inr (stripLiveNW bo qo side.1 side.2.1 ?_ ?_),?_⟩
    · have h := wo.2.2.2
      omega
    · dsimp [u];omega
    · intro f fm
      obtain ⟨notCap,ns⟩ := stripBlackNW side.1 side.2.1 (by dsimp [u];omega)
        (stripNotAdjNW strip) fm
      have near := fm.2.1
      simp only [KAdj,abs_le] at near
      refine ⟨notCap,ih U qo fm.1 ns (by dsimp [u];omega) ?_ ?_ ?_⟩
      · simp [u,abs_le]
        simp only [abs_le] at dc
        omega
      · dsimp [u];omega
      · dsimp [u];omega

#print axioms stripBlackNW
#print axioms walkStripNW
end OMA.S_oeis_a225551.NearWestTrial
