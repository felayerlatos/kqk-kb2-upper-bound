import L58Witness

namespace OMA.S_oeis_a225551.SolLower59
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57 SolLower58
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def MatePlaced59 (n : ℕ) (w Q b : P45) : Prop :=
  Attacked w Q b ∧ ¬∃ f, BMove n w Q b f

local macro "geo59" : tactic =>
  `(tactic| (simp [sb52,loc45,OnBoard,KAdj,DefenseLine,Edge,sideDist42,Face52,Eligible42,
    Prod.ext_iff,abs_le,spread,max_le_iff] at * <;> omega))

/-- One actual turn, with no assumption about the mating
side. The King cannot supply the final move. -/
theorem oneMate59 {n : ℕ} {w q b : P45} (nn : 2≤n) (st : Start n w q b) :
    Win n 1 w q b ↔ ∃ Q, WMove n w q b w Q ∧ MatePlaced59 n w Q b := by
  constructor
  · rintro ⟨U,Q,m,live,all⟩
    have none : ¬∃ f, BMove n U Q b f := by
      rintro ⟨f,rep⟩
      exact (all f rep).2.elim
    have ck : Attacked U Q b := live.resolve_right none
    have t := (realMateGeometry nn st m ck none).1
    subst U
    exact ⟨Q,m,ck,none⟩
  · rintro ⟨Q,m,ck,none⟩
    exact ⟨w,Q,m,Or.inl ck,fun f r=>(none ⟨f,r⟩).elim⟩

private theorem stationaryReach59 {n : ℕ} {w q b Q : P45}
    (m : WMove n w q b w Q) :
    OnBoard n Q ∧ Q≠b ∧ Reach (fun p=>p=w ∨ p=b) q Q := by
  rcases m with a|move
  · exact (a.2.2.1.1 rfl).elim
  · exact ⟨move.2.1,move.2.2.2.1,move.2.2.2.2⟩

/-- Complete placement list for an interior South file with
the escort a Knight's displacement away, (s,2). The legal
route of the Queen from her current position is a separate
test. This list is not just the set of reachable checks. -/
theorem skewSouthTargets59 {n : ℕ} {x s : ℤ} {Q : P45}
    (nn : 3≤n) (left : 2≤x) (right : x+2<(n:ℤ))
    (sign : s= -1 ∨ s=1)
    (on : OnBoard n Q) (nb : Q≠(x,0)) :
    MatePlaced59 n (x+s,2) Q (x,0) ↔ Q=(x,1) ∨ Q=(x-2*s,0) := by
  constructor
  · intro h
    have opt := lastSouthRay58 (n:=n) (x:=x) (u:=x+s) (by geo59) (by geo59) on h.1 h.2
    rcases opt with rim|above
    · have noClose : ¬ KAdj (x,0) Q := by
        intro hop
        have r : BMove n (x+s,2) Q (x,0) Q :=
          ⟨on,hop,by geo59,by geo59,Or.inl rfl⟩
        exact h.2 ⟨Q,r⟩
      have leftUp : DefenseLine Q (x-s,1) := by
        by_contra! off
        have r : BMove n (x+s,2) Q (x,0) (x-s,1) := by
          rcases sign with rfl|rfl <;>
           exact ⟨by geo59,by geo59,by geo59,by geo59,Or.inr (centre_not_attacked off)⟩
        exact h.2 ⟨_,r⟩
      right
      rcases sign with rfl|rfl <;> geo59
    · exact Or.inl above
  · rintro (rfl|rfl)
    · refine ⟨nearQueen46 (by geo59),?_⟩
      rintro ⟨f,r⟩
      have adj := r.2.1
      have bo := r.1
      have sep := r.2.2.2.1
      have ne : f≠(x,1) := by
        intro e
        subst f
        exact sep (by rcases sign with rfl|rfl <;> geo59)
      exact (r.2.2.2.2.resolve_left ne) (nearQueen46 (by geo59))
    · refine ⟨sameRow49 (by rcases sign with rfl|rfl <;> geo59) rfl (by geo59),?_⟩
      rintro ⟨f,r⟩
      have adj := r.2.1
      have bo := r.1
      have sep := r.2.2.2.1
      have ne : f≠(x-2*s,0) := by rcases sign with rfl|rfl <;> geo59
      have off := r.2.2.2.2.resolve_left ne
      by_cases y : f.2=0
      · exact off (sameRow49 ne.symm y.symm (by geo59))
      · have yy : f.2=1 := by geo59
        have xx : f.1=x-s := by
          by_contra! neq
          exact sep (by rcases sign with rfl|rfl <;> geo59)
        exact off (nearQueen46 (by rcases sign with rfl|rfl <;> geo59))

/-- The actual mate is the intersection of a geometric
landing-set of size two and the Queen's legal reach from
her old square. Occupied-ray blockers matter in Reach. -/
theorem skewSouthOne59 {n : ℕ} {x s : ℤ} {q : P45}
    (nn : 3≤n) (left : 2≤x) (right : x+2<(n:ℤ))
    (sg : s= -1 ∨ s=1) (st : Start n (x+s,2) q (x,0)) :
    Win n 1 (x+s,2) q (x,0) ↔
      ∃ Q, WMove n (x+s,2) q (x,0) (x+s,2) Q ∧ (Q=(x,1) ∨ Q=(x-2*s,0)) := by
  rw [oneMate59 (by omega) st]
  constructor
  · rintro ⟨Q,m,last⟩
    obtain ⟨on,nb,_⟩ := stationaryReach59 m
    exact ⟨Q,m,(skewSouthTargets59 nn left right sg on nb).1 last⟩
  · rintro ⟨Q,m,last⟩
    obtain ⟨on,nb,_⟩ := stationaryReach59 m
    exact ⟨Q,m,(skewSouthTargets59 nn left right sg on nb).2 last⟩

theorem southNoRoute59 {n : ℕ} {x s : ℤ} {q : P45}
    (nn : 3≤n) (left : 2≤x) (right : x+2<(n:ℤ))
    (sg : s= -1 ∨ s=1) (st : Start n (x+s,2) q (x,0))
    (noUp : ¬Reach (fun p=>p=(x+s,2) ∨ p=(x,0)) q (x,1))
    (noRim : ¬Reach (fun p=>p=(x+s,2) ∨ p=(x,0)) q (x-2*s,0)) :
    ¬Win n 1 (x+s,2) q (x,0) := by
  intro win
  obtain ⟨Q,m,last⟩ := (skewSouthOne59 nn left right sg st).1 win
  rcases last with rfl|rfl
  · exact noUp (stationaryReach59 m).2.2
  · exact noRim (stationaryReach59 m).2.2

theorem mirroredNoLine59 {n : ℕ} {x s : ℤ} (nn : 3≤n) (left : 2≤x)
    (right : x+2<(n:ℤ)) (sg : s= -1 ∨ s=1) (st : Start n (x+s,2) (x-s,3) (x,0)) :
    ¬Win n 1 (x+s,2) (x-s,3) (x,0) := by
  apply southNoRoute59 nn left right sg st
  · intro path
    have e := reachLine51 path
    rcases sg with rfl|rfl <;> geo59
  · intro path
    have e := reachLine51 path
    rcases sg with rfl|rfl <;> geo59

#print axioms oneMate59
#print axioms skewSouthTargets59
#print axioms skewSouthOne59
#print axioms southNoRoute59
#print axioms mirroredNoLine59
end OMA.S_oeis_a225551.SolLower59

