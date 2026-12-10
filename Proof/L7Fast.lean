module
public import L7Clock
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower7
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,diag,rootQ,rootW,rootB,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

theorem firstKingOptions {s : ℕ} {W : P4} :
    WMove (2*s+9) rootW rootQ (rootB s) W rootQ ↔ W=(0,1) ∨ W=(1,1) := by
  constructor
  · intro m
    have step := (sameQueenKing m).1
    rcases m with ⟨_,on,adj,ne,_⟩|⟨eq,_⟩
    · rcases W with ⟨x,y⟩
      simp [OnBoard,KAdj,abs_le,Prod.ext_iff,rootW,rootQ] at on adj ne ⊢
      omega
    · exact (step.1 eq.symm).elim
  · rintro (rfl|rfl) <;> exact Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩

/-- Of all legal first queen moves, exactly these two put the queen
    where Black may capture it immediately. These are closed root
    departures, not assumptions about a winning first move. -/
theorem rootImmediateQueenLoss {s : ℕ} {Q : P4} :
    (WMove (2*s+9) rootW rootQ (rootB s) rootW Q ∧
      BMove (2*s+9) rootW Q (rootB s) Q) ↔ Q=tr s 5 4 ∨ Q=checkQ s := by
  constructor
  · rintro ⟨m,r⟩
    rcases m with ⟨_,_,walk,_⟩|⟨_,_,_,_,d,dd,l,ln,loc,_⟩
    · exact (walk.1 rfl).elim
    · have adj := r.2.1
      simp [KAdj,abs_le,rootB,tr] at adj
      rw [loc] at adj ⊢
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
      rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [rootQ,tr,Prod.ext_iff] at adj ⊢ <;> omega
  · rintro (rfl|rfl)
    · refine ⟨Or.inr ⟨rfl,by geo,by geo,by geo,(1,1),by decide,s+4,by omega,by geo,?_⟩,
        ⟨by geo,by geo,by geo,by geo,Or.inl rfl⟩⟩
      intro l _ _ e
      rcases e with e|e <;> simp [rootW,rootB,tr,rootQ,Prod.ext_iff] at e <;> omega
    · refine ⟨Or.inr ⟨rfl,by geo,by geo,by geo,(1,1),by decide,s+5,by omega,by geo,?_⟩,
        ⟨by geo,by geo,by geo,by geo,Or.inl rfl⟩⟩
      intro l _ _ e
      rcases e with e|e <;> simp [rootW,rootB,tr,rootQ,Prod.ext_iff] at e <;> omega

theorem immediateQueenBranchClosed {s k : ℕ} {Q : P4} (h : Q=tr s 5 4 ∨ Q=checkQ s) :
    ¬(∀ f, BMove (2*s+9) rootW Q (rootB s) f → f≠Q ∧ Win (2*s+9) k rootW Q f) := by
  intro all
  exact (all Q ((rootImmediateQueenLoss.mpr h).2)).1 rfl

theorem a2AddsClock {s l : ℕ} {f B : P4}
    (p : Played (2*s+9) l (0,1) rootQ f (center s) (checkQ s) B) :
    s+6≤1+l :=
  departureClock (j:=0) (Or.inl ⟨rfl,Or.inl (by decide)⟩) p

private def fastBeat (s r : ℕ) : P4 :=
  if r%2=0 then Bc s else rootB s

private theorem fastTail (s r j : ℕ) (finish : j+r=s+3) :
    Played (2*s+9) r (diag j) rootQ (fastBeat s r) (Wc s) rootQ (Bc s) := by
  induction r generalizing j with
  | zero =>
    have h : j=s+3 := by omega
    rw [h]
    have e : diag (s+3)=Wc s := by geo
    rw [e]
    simpa [fastBeat] using (Played.nil (Wc s) rootQ (Bc s))
  | succ r ih =>
    have m : WMove (2*s+9) (diag j) rootQ (fastBeat s (r+1)) (diag (j+1)) rootQ := by
      unfold fastBeat
      split <;> exact Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩
    have rply : BMove (2*s+9) (diag (j+1)) rootQ (fastBeat s (r+1)) (fastBeat s r) := by
      by_cases even : r%2=0
      · have odd : (r+1)%2≠0 := by omega
        simp only [fastBeat,even,odd,if_true,if_false]
        exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
      · have odd : (r+1)%2=0 := by omega
        simp only [fastBeat,even,odd,if_true,if_false]
        exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    have cap : fastBeat s r≠rootQ := by unfold fastBeat; split <;> geo
    exact .step m rply cap (ih (j+1) (by omega))

private theorem firstFastContact (s : ℕ) :
    Played (2*s+9) (s+3) rootW rootQ (rootB s) (Wc s) rootQ (Bc s) := by
  have m : WMove (2*s+9) rootW rootQ (rootB s) (diag 1) rootQ :=
    firstKingOptions.mpr (Or.inr rfl)
  by_cases even : (s+2)%2=0
  · have r : BMove (2*s+9) (diag 1) rootQ (rootB s) (fastBeat s (s+2)) := by
      simp only [fastBeat,even,if_true]
      exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    have no : fastBeat s (s+2)≠rootQ := by
      simp only [fastBeat,even,if_true]
      geo
    exact .step m r no (fastTail s (s+2) 1 (by omega))
  · let b := tr s 4 4
    have r : BMove (2*s+9) (diag 1) rootQ (rootB s) b :=
      ⟨by unfold b;geo,by unfold b;geo,by unfold b;geo,by unfold b;geo,
        Or.inr (centre_not_attacked (by unfold b;geo))⟩
    have no : b≠rootQ := by unfold b;geo
    have m2 : WMove (2*s+9) (diag 1) rootQ b (diag 2) rootQ :=
      Or.inl ⟨rfl,by geo,by geo,by geo,by unfold b;geo,by unfold b;geo⟩
    have even' : (s+1)%2=0 := by omega
    have r2 : BMove (2*s+9) (diag 2) rootQ b (fastBeat s (s+1)) := by
      simp only [fastBeat,even',if_true]
      unfold b
      exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    have no2 : fastBeat s (s+1)≠rootQ := by
      simp only [fastBeat,even',if_true]
      geo
    exact .step m r no (.step m2 r2 no2 (fastTail s (s+1) 2 (by omega)))

/-- The check at contact can be played directly from b1. The omitted
    preliminary queen shift is not a geometric necessity. -/
theorem checkStraightFromRootQueen (s : ℕ) :
    WMove (2*s+9) (Wc s) rootQ (Bc s) (Wc s) (checkQ s) := by
  refine Or.inr ⟨rfl,by geo,by geo,by geo,(1,1),by decide,s+5,by omega,by geo,?_⟩
  intro j _ _ eq
  rcases eq with eq|eq <;> simp [rootQ,tr,Prod.ext_iff] at eq <;> omega

theorem fastArrival {s : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    Played (2*s+9) (s+5) rootW rootQ (rootB s) (center s) (checkQ s) (tr s i 6) := by
  obtain ⟨C,r,m,r2⟩ := returnFromCheck (s:=s) lo hi
  have ne : C≠checkQ s := by
    have K := r.2.1
    intro eq
    rw [eq] at K
    simp [KAdj,abs_le,tr] at K
  have next : Played (2*s+9) 2 (Wc s) rootQ (Bc s) (center s) (checkQ s) (tr s i 6) :=
    .step (checkStraightFromRootQueen s) r ne (.step m r2 (by geo) (.nil ..))
  have joined := playedJoin (firstFastContact s) next
  exact joined

theorem fasterThanPrepared {s : ℕ} (pos : 0<s) {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    ∃ l, l<s+5+savedSetup s ∧
      Played (2*s+9) l rootW rootQ (rootB s) (center s) (checkQ s) (tr s i 6) :=
  ⟨s+5,by simp [savedSetup,show s≠0 by omega],fastArrival lo hi⟩

#print axioms firstKingOptions
#print axioms rootImmediateQueenLoss
#print axioms immediateQueenBranchClosed
#print axioms a2AddsClock
#print axioms fastArrival
#print axioms fasterThanPrepared
end OMA.S_oeis_a225551.SolLower7
