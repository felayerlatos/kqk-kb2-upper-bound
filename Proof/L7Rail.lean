module
public import L7Clock
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower7
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,diag,rootQ,rootW,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

/-- Keep Black in capture range of the sole queen destination of the
    shortest possible central arrival. It is not an attempt to force
    that arrival. -/
def RailSeat (s : ℤ) (b : P4) : Prop :=
  b=tr s 5 5 ∨ b=tr s 5 6 ∨ b=tr s 6 6

theorem railDepth {s : ℕ} {b : P4} (p : RailSeat s b) :
    Edge (2*s+9) ((s:ℤ)+2) b := by
  rcases p with rfl|rfl|rfl <;> geo

theorem takeAtRail {s j : ℕ} {b : P4} (lim : j≤s+4) (p : RailSeat s b) :
    BMove (2*s+9) (diag j) (checkQ s) b (checkQ s) := by
  rcases p with rfl|rfl|rfl <;> exact ⟨by geo,by geo,by geo,by geo,Or.inl rfl⟩

/-- Black may toggle the upper pair until White reaches the actual
    centre. At the centre the spare seat keeps the queen capture live. -/
theorem keepRail {s j : ℕ} {b : P4} (lim : j≤s+4) (p : RailSeat s b)
    (wm : WMove (2*s+9) (diag j) rootQ b (diag (j+1)) rootQ) :
    j+1≤s+4 ∧ ∃ f, BMove (2*s+9) (diag (j+1)) rootQ b f ∧ f≠rootQ ∧ RailSeat s f := by
  have safe := (sameQueenKing wm).2
  have fit : j+1≤s+4 := by
    by_contra h
    have J : j+1=s+5 := by omega
    rw [J] at safe
    rcases p with rfl|rfl|rfl <;> simp [diag,tr,KAdj,abs_le,Prod.ext_iff] at safe
  refine ⟨fit,?_⟩
  by_cases mid : j+1=s+4
  · rcases p with rfl|rfl|rfl
    · rw [mid] at safe
      simp [diag,tr,KAdj,abs_le,Prod.ext_iff] at safe
    · exact ⟨tr s 6 6,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
        by geo,Or.inr (Or.inr rfl)⟩
    · exact ⟨tr s 5 6,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
        by geo,Or.inr (Or.inl rfl)⟩
  · rcases p with rfl|rfl|rfl
    · exact ⟨tr s 5 6,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
        by geo,Or.inr (Or.inl rfl)⟩
    · exact ⟨tr s 5 5,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
        by geo,Or.inl rfl⟩
    · exact ⟨tr s 5 6,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
        by geo,Or.inr (Or.inl rfl)⟩

theorem moveOnRailClasses {s j : ℕ} {b W Q : P4}
    (m : WMove (2*s+9) (diag j) rootQ b W Q) :
    (W=diag (j+1) ∧ Q=rootQ) ∨ (W=diag j ∧ Q=checkQ s) ∨ Departure s j W Q := by
  have orig := m
  rcases m with ⟨h,_,adj,_⟩ | ⟨eq,_⟩
  · by_cases a : W=diag (j+1)
    · exact Or.inl ⟨a,h⟩
    · have floor : W.1≤(j:ℤ) ∨ W.2≤(j:ℤ) := by
        simp [KAdj,Prod.ext_iff,abs_le,diag] at a adj ⊢
        omega
      exact Or.inr (Or.inr (Or.inl ⟨h,floor⟩))
  · by_cases goal : Q=checkQ s
    · exact Or.inr (Or.inl ⟨eq,goal⟩)
    · have ne : Q≠rootQ := by
        rintro rfl
        exact (sameQueenKing orig).1.1 eq.symm
      exact Or.inr (Or.inr (Or.inr ⟨eq,ne,goal⟩))

/-- Real departure from the selected rail: the full old Win budget
    continues after the same black reply, never a fictional replay. -/
structure RailExit (s T : ℕ) where
  j : ℕ
  k : ℕ
  b : P4
  W : P4
  Q : P4
  f : P4
  path : Played (2*s+9) j rootW rootQ (rootB s) (diag j) rootQ b
  seats : RailSeat s b
  cap : j≤s+4
  white : WMove (2*s+9) (diag j) rootQ b W Q
  off : Departure s j W Q
  reply : BMove (2*s+9) W Q b f
  start : Start (2*s+9) W Q f
  tail : Win (2*s+9) k W Q f
  time : j+1+k=T
  physical : Edge (2*s+9) ((s:ℤ)+1) f
  fixed : Fixed (2*s+9) (s:ℤ) Q k W f

private theorem takeExit {s j k : ℕ} {b : P4} (reset : OddResetAt s)
    (hist : Played (2*s+9) j rootW rootQ (rootB s) (diag j) rootQ b)
    (seat : RailSeat s b) (lim : j≤s+4) (st : Start (2*s+9) (diag j) rootQ b)
    (win : Win (2*s+9) k (diag j) rootQ b) :
    Nonempty (RailExit s (j+k)) := by
  induction k generalizing j b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨W,Q,m,_,all⟩ := win
    rcases moveOnRailClasses m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|off
    · obtain ⟨lim',f,r,cap,seat'⟩ := keepRail lim seat m
      have tail := ih (playedJoin hist (.step m r cap (.nil ..))) seat' lim'
        (stepStart st m r cap) (all f r).2
      rwa [show j+1+k=j+(k+1) by omega] at tail
    · exact ((all (checkQ s) (takeAtRail lim seat)).1 rfl).elim
    · have ed := railDepth seat
      obtain ⟨_,_,_,ne,_⟩ := afterPlacement st m
      obtain ⟨f,r,cap|hold⟩ := reset k (m:=(s:ℤ)+2) (by omega) (by omega) ed ne (legalFar st m)
      · exact ((all f r).1 cap).elim
      · have move := r.2.1
        have p : Edge (2*s+9) ((s:ℤ)+1) f := by
          simp [Edge,KAdj,abs_le] at ed move ⊢
          omega
        have q : Fixed (2*s+9) (s:ℤ) Q k W f := by
          simpa [show (s:ℤ)+2-2=s by omega] using hold
        have no := (all f r).1
        exact ⟨⟨j,k,b,W,Q,f,hist,seat,lim,m,off,r,stepStart st m r no,(all f r).2,
          by omega,p,q⟩⟩

/-- All real winning White plans. On the selected prefix no direct
    one-queen diagonal entry can survive, and every surviving
    departure already accounts for the missing unit IF it later enters. -/
theorem rootRailExit {s T : ℕ} (reset : OddResetAt s)
    (win : Win (2*s+9) T rootW rootQ (rootB s)) :
    Nonempty (RailExit s T) := by
  have r := takeExit reset (Played.nil rootW rootQ (rootB s)) (Or.inl rfl)
    (j:=0) (by omega) (diagonalRootStart s) win
  simpa using r

theorem countedEntry {s T l k : ℕ} {i : ℤ} (reset : OddResetAt s) (e : RailExit s T)
    (lo : 2≤i) (hi : i≤4)
    (p : Played (2*s+9) l e.W e.Q e.f (center s) (checkQ s) (tr s i 6))
    (budget : e.j+1+l+k≤T) (tail : Win (2*s+9) k (center s) (checkQ s) (tr s i 6)) :
    5*(s:ℤ)+20≤2*(T:ℤ) := by
  have time := departureClock e.off p
  have h := rootAtEntry reset lo hi (r:=e.j+1+l) (by omega) (playedStart p e.start) tail
  omega

/-- In a shorter claimed winning budget the selected rail exit must
    avoid every central continuation that still carries its Win budget.
    This does not assert that such a non-entry channel is impossible. -/
theorem rootSpliceOrNoArrival {s T : ℕ} (reset : OddResetAt s)
    (win : Win (2*s+9) T rootW rootQ (rootB s)) :
    5*(s:ℤ)+20≤2*(T:ℤ) ∨
      ∃ e : RailExit s T, ∀ {i : ℤ} {l k : ℕ}, 2≤i → i≤4 →
        Played (2*s+9) l e.W e.Q e.f (center s) (checkQ s) (tr s i 6) →
        e.j+1+l+k≤T → ¬Win (2*s+9) k (center s) (checkQ s) (tr s i 6) := by
  by_cases good : 5*(s:ℤ)+20≤2*(T:ℤ)
  · exact Or.inl good
  · obtain ⟨e⟩ := rootRailExit reset win
    exact Or.inr ⟨e,fun lo hi p budget tail => good (countedEntry reset e lo hi p budget tail)⟩

/-- Old oddInterior is an exact alternative at the same real exit.
    This is its additive bound, not a claim that it pays the new aim. -/
theorem oldExitLedger {s T : ℕ} (prior : OddCapAt (s+4)) (p : RailExit s T) {e g : ℤ}
    (ew : Edge (2*s+9) e p.W) (gb : Edge (2*s+9) g p.f) :
    2*((p.j:ℤ)+1)+2*e+min g ((s:ℤ)+3)-5≤2*(T:ℤ) := by
  obtain ⟨_,qo,bo,_,qb,wb,apart,safe⟩ := p.start
  have sep : Apart p.W p.f := by
    simp [Apart,KAdj,abs_le,Prod.ext_iff] at wb apart ⊢
    omega
  have old := prior (k:=p.k) (w:=p.W) (q:=p.Q) (b:=p.f) (e:=e) (g:=g)
  rw [show 2*(s+4)+1=2*s+9 by omega] at old
  have lower := old (by omega) ew gb bo qo qb sep safe p.tail
  have t := p.time
  have m : min g ((s:ℤ)+3)=min g (((s+4:ℕ):ℤ)-1) := by congr 1 <;> omega
  rw [m]
  omega

/-- Even at the most favourable geometry the old local certificate on
    THIS immediate cut misses the h+2 entry target by four doubled units. -/
theorem oldExitCeiling {s T : ℕ} (p : RailExit s T) {e g : ℤ}
    (ew : Edge (2*s+9) e p.W) :
    2*((p.j:ℤ)+1)+2*e+min g ((s:ℤ)+3)-5≤5*(s:ℤ)+16 := by
  have j := p.cap
  have cap := min_le_right g ((s:ℤ)+3)
  unfold Edge at ew
  omega

#print axioms takeAtRail
#print axioms keepRail
#print axioms rootRailExit
#print axioms countedEntry
#print axioms rootSpliceOrNoArrival
#print axioms oldExitLedger
#print axioms oldExitCeiling
end OMA.S_oeis_a225551.SolLower7
