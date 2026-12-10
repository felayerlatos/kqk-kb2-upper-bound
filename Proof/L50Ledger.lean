import L50Path
import L49Link

namespace OMA.S_oeis_a225551.SolLower50
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "ledgerGeo50" : tactic =>
  `(tactic| (simp [tightW50,tightB50,altWest50,altNorth50,clashW50,longQ50,nose50,muzzle50,
    loc45,OnBoard,KAdj,DefenseLine,sideDist42,cap50,eastWestOffset49,lead49,sumDepth49,
    Eligible42,Prod.ext_iff,abs_le] at * <;> omega))

private theorem remainInt50 {L : ℤ} {g : ℕ} (room : (g:ℤ)+8≤L) :
    (remain50 L g:ℤ)=2*L-2*(g:ℤ)-8 := by
  unfold remain50
  omega

theorem budgetSplit50 {L : ℤ} {g : ℕ} (room : (g:ℤ)+8≤L) :
    L+4+((g+3:ℕ):ℤ)+(remain50 L g:ℤ)=3*L-(g:ℤ)-1 := by
  rw [remainInt50 room]
  omega

private theorem nextInt50 {L : ℤ} {g : ℕ} (room : (g:ℤ)+8≤L) :
    ((remain50 L g-1:ℕ):ℤ)=2*L-2*(g:ℤ)-9 := by
  have h := remainInt50 room
  omega

/-- Legal position and exact short budget: both East and South are
tight, remain eligible after every reply, and no reply preserves
both. The independently good seats are different. -/
theorem simultaneousFail50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (pos : 1≤g)
    (room : (g:ℤ)+8≤L) :
    let w := tightW50 L g
    let U := clashW50 L g
    let b := tightB50 L g
    let Q := longQ50 L
    let k := remain50 L g
    let A := lowWhite43 L
    let C := westSeat43 L
    WMove n w Q b U Q ∧
    LeadSafe49 n (g+3) k (cap50 (g:ℤ)) A C w b ∧
    Eligible42 n k w b .east ∧ Eligible42 n k w b .south ∧
    (∀ f, BMove n U Q b f →
      Eligible42 n (k-1) U f .east ∧ Eligible42 n (k-1) U f .south ∧
      ¬LeadSafe49 n (g+4) (k-1) (cap50 (g:ℤ)) A C U f) ∧
    (∃ f, BMove n U Q b f ∧ lead49 n .east A C U f (g+4)≤cap50 (g:ℤ) .east) ∧
    (∃ f, BMove n U Q b f ∧ lead49 n .south A C U f (g+4)≤cap50 (g:ℤ) .south) := by
  dsimp only
  have k := remainInt50 room
  have k' := nextInt50 room
  have r (f : P45) := crossTable50 (x:=(g:ℤ)+4) board (by omega) (by omega) f
  have a : ∀ s, lead49 n s (lowWhite43 L) (westSeat43 L)
      (tightW50 L g) (tightB50 L g) (g+3)≤cap50 (g:ℤ) s := by
    intro s
    cases s <;> ledgerGeo50
  refine ⟨Or.inl ⟨rfl,by ledgerGeo50,by ledgerGeo50,by ledgerGeo50,by ledgerGeo50,by ledgerGeo50⟩,
    fun s _=>a s,by ledgerGeo50,by ledgerGeo50, ?_,?_,?_⟩
  · intro f b
    rcases (r f).1 b with h|h|h
    · subst f
      refine ⟨by ledgerGeo50,by ledgerGeo50,?_⟩
      intro bad
      have hin := bad .south (by ledgerGeo50)
      ledgerGeo50
    · subst f
      refine ⟨by ledgerGeo50,by ledgerGeo50,?_⟩
      intro bad
      have hin := bad .east (by ledgerGeo50)
      ledgerGeo50
    · subst f
      refine ⟨by ledgerGeo50,by ledgerGeo50,?_⟩
      intro bad
      have hin := bad .east (by ledgerGeo50)
      ledgerGeo50
  · refine ⟨loc45 L ((g:ℤ)+4) (-((g:ℤ)+4)),(r _).2 (Or.inl rfl),by ledgerGeo50⟩
  · refine ⟨loc45 L (((g:ℤ)+4)+1) (2-((g:ℤ)+4)),(r _).2 (Or.inr (Or.inr rfl)),by ledgerGeo50⟩

theorem westSkipsPrinted50 {n g : ℕ} {L : ℤ} :
    ¬WMove n (tightW50 L g) (longQ50 L) (altWest50 L g) (clashW50 L g) (longQ50 L) := by
  intro h
  rcases h with king|queen
  · exact king.2.2.2.2.2 (by ledgerGeo50)
  · have a := queen.1
    ledgerGeo50

/-- The west alternative covers EVERY next white move. On a
king move the same fixed black reply works without seeing which
step was chosen. On a queen move a legal reply cannot increase
the signed bill. All alternatives are on the same round clock. -/
theorem westRescue50 {n g : ℕ} {L : ℤ} {U V : P45} (board : (n:ℤ)=2*L+1) (pos : 1≤g)
    (room : (g:ℤ)+8≤L)
    (mv : WMove n (tightW50 L g) (longQ50 L) (altWest50 L g) U V)
    (existsRep : ∃ f, BMove n U V (altWest50 L g) f) :
    ∃ f, BMove n U V (altWest50 L g) f ∧
      LeadSafe49 n (g+4) (remain50 L g-1) (cap50 (g:ℤ)) (lowWhite43 L) (westSeat43 L) U f ∧
      ¬(lead49 n .east (lowWhite43 L) (westSeat43 L) U f (g+4)=cap50 (g:ℤ) .east ∧
        lead49 n .south (lowWhite43 L) (westSeat43 L) U f (g+4)=cap50 (g:ℤ) .south) := by
  have slack (a : Side42) (h : a≠.south) :
      lead49 n a (lowWhite43 L) (westSeat43 L) (tightW50 L g) (altWest50 L g) (g+3)<cap50 (g:ℤ) a := by
    cases a <;> ledgerGeo50
  have idx : g+3+1=g+4 := by omega
  have sx : lead49 n .south (lowWhite43 L) (westSeat43 L)
      (tightW50 L g) (altWest50 L g) (g+3)=cap50 (g:ℤ) .south := by ledgerGeo50
  rcases mv with km|qm
  · have same := km.1
    subst V
    have step := km.2.2.1
    have legal : ¬KAdj U (altWest50 L g) := km.2.2.2.2.2
    have rep : BMove n U (longQ50 L) (altWest50 L g) (tightB50 L g) :=
      ⟨by ledgerGeo50,by ledgerGeo50,by ledgerGeo50,by ledgerGeo50,
        Or.inr (centre_not_attacked (by ledgerGeo50))⟩
    have move : WMove n (tightW50 L g) (longQ50 L) (altWest50 L g) U (longQ50 L) := Or.inl km
    have check (a : Side42) :
        lead49 n a (lowWhite43 L) (westSeat43 L) U (tightB50 L g) (g+4)≤
          lead49 n a (lowWhite43 L) (westSeat43 L) (tightW50 L g) (altWest50 L g) (g+3)+1 ∧
        (lead49 n a (lowWhite43 L) (westSeat43 L) (tightW50 L g) (altWest50 L g) (g+3)<
          lead49 n a (lowWhite43 L) (westSeat43 L) U (tightB50 L g) (g+4) ↔
          jointStep47 n a (tightW50 L g) U (altWest50 L g) (tightB50 L g)=1) := by
      simpa only [idx] using leadRound49 (a:=a) (s:=g+3) (A:=lowWhite43 L) (C:=westSeat43 L) move rep
    have southDown := leadStep49 (n:=n) (s:=g+3) (a:=.south) (A:=lowWhite43 L) (C:=westSeat43 L)
      move (f:=tightB50 L g) (by ledgerGeo50)
    rw [idx] at southDown
    refine ⟨_,rep,?_,?_⟩
    · intro a _
      by_cases face : a=.south
      · subst a
        omega
      · have h := slack a face
        have q := (check a).1
        omega
    · intro bad
      have fee : jointStep47 n .east (tightW50 L g) U (altWest50 L g) (tightB50 L g)=1 := by
        have h := slack .east (by decide)
        apply (check .east).2.1
        have e := bad.1
        omega
      have growU : (tightW50 L g).1+1=U.1 := by
        unfold jointStep47 at fee
        split at fee
        · rename_i charges
          have x := charges.1
          simp [sideDist42] at x
          omega
        · omega
      have higher : U.2=(tightW50 L g).2+1 := by
        by_contra! away
        exact legal (by ledgerGeo50)
      have debt := bad.2
      ledgerGeo50
  · have same := qm.1
    subst U
    obtain ⟨f,rep⟩ := existsRep
    have move : WMove n (tightW50 L g) (longQ50 L) (altWest50 L g) (tightW50 L g) V := Or.inr qm
    have noIncrease (a : Side42) : lead49 n a (lowWhite43 L) (westSeat43 L) (tightW50 L g) f (g+4)≤
        lead49 n a (lowWhite43 L) (westSeat43 L) (tightW50 L g) (altWest50 L g) (g+3) := by
      have h := (leadRound49 (a:=a) (A:=lowWhite43 L) (C:=westSeat43 L) (s:=g+3) move rep).2
      by_contra! paid
      have bit := h.1 paid
      unfold jointStep47 at bit
      split at bit <;> omega
    refine ⟨f,rep,?_,?_⟩
    · intro a _
      by_cases face : a=.south
      · subst a
        exact le_trans (noIncrease .south) (le_of_eq sx)
      · exact le_trans (noIncrease a) (le_of_lt (slack a face))
    · intro bad
      have h := noIncrease .east
      have e := bad.1
      have p := slack .east (by decide)
      omega

#print axioms budgetSplit50
#print axioms simultaneousFail50
#print axioms westSkipsPrinted50
#print axioms westRescue50
end OMA.S_oeis_a225551.SolLower50
