module
public import L9Motif
public import L9Repay
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower9
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower8
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem unMark (x y : ℤ) (flip : Bool) (U : P4) : ∃ u, U=mark x y flip u := by
  obtain ⟨a,rfl⟩ := unTile (x,y) U
  exact ⟨hand flip a,by cases flip <;> simp [mark,hand,tile]⟩

private theorem markEq {x y : ℤ} {flip : Bool} {a b : P4} :
    mark x y flip a=mark x y flip b ↔ a=b := by
  cases flip <;> simp [mark,hand,tile,Prod.ext_iff]

private theorem markAdj {x y : ℤ} {flip : Bool} {a b : P4} :
    KAdj (mark x y flip a) (mark x y flip b) ↔ KAdj a b := by
  cases flip <;> simp [mark,hand,tile,KAdj,Prod.ext_iff,abs_le] <;> omega

private theorem markApart {x y : ℤ} {flip : Bool} {a b : P4} :
    Apart (mark x y flip a) (mark x y flip b) ↔ Apart a b := by
  cases flip <;> simp [mark,hand,tile,Apart] <;> omega

private theorem markLine {x y : ℤ} {flip : Bool} {a b : P4} :
    DefenseLine (mark x y flip a) (mark x y flip b) ↔ DefenseLine a b := by
  cases flip <;> simp [mark,hand,tile,DefenseLine] <;> omega

private theorem edgeInward {n : ℕ} {x y : ℤ} {flip : Bool} {w q b f : P4}
    (on : OnBoard n (mark x y flip f)) (adj : KAdj b f)
    (sep : Apart w f) (open_ : f=q ∨ ¬DefenseLine q f) :
    BMove n (mark x y flip w) (mark x y flip q) (mark x y flip b) (mark x y flip f) := by
  have sep' : Apart (mark x y flip w) (mark x y flip f) := markApart.mpr sep
  rcases open_ with rfl|off
  · refine ⟨on,markAdj.mpr adj,?_,?_,Or.inl rfl⟩
    · intro h
      unfold Apart at sep'
      simp [h] at sep' <;> omega
    · intro h
      simp [Apart,KAdj,abs_le] at sep' h
      omega
  · exact replyOffRay on (markAdj.mpr adj) sep' (fun h => off (markLine.mp h))

/-- Deliberately take the earlier staggered check's farther reply
    (-1,4), not (0,4). Against ALL following king moves we either
    recover an inward rank or isolate the only still-unpaid king move. -/
theorem outerBetterKing {n : ℕ} {x y : ℤ} {flip : Bool} {U : P4} (room : LaneRoom n x y)
    (m : WMove n (mark x y flip (-1,1)) (mark x y flip (1,1)) (mark x y flip (-1,4))
      U (mark x y flip (1,1))) :
    (∃ F, BMove n U (mark x y flip (1,1)) (mark x y flip (-1,4)) F ∧ F.2=y+3) ∨
      U=mark x y flip (-1,2) ∧
      BMove n U (mark x y flip (1,1)) (mark x y flip (-1,4)) (mark x y flip (0,4)) := by
  obtain ⟨u,rfl⟩ := unMark x y flip U
  have mv : KAdj (-1,1) u := markAdj.mp (sameQueenKing m).1
  have ub := mv
  simp only [KAdj,abs_le,Prod.fst,Prod.snd] at ub
  by_cases e : u=(-1,2)
  · subst u
    exact Or.inr ⟨rfl,edgeInward (markOn room (by decide) (by decide)) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega)⟩
  · left
    by_cases col : u.1=0
    · have h : Apart u (-2,3) := by simp [Apart,col]
      exact ⟨mark x y flip (-2,3),edgeInward (markOn room (by decide) (by decide))
        (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) h (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega),rfl⟩
    · have h : Apart u (0,3) := by
        simp [Apart,Prod.ext_iff] at e ⊢
        omega
      exact ⟨mark x y flip (0,3),edgeInward (markOn room (by decide) (by decide))
        (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) h (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega),rfl⟩

/-- At the isolated near king node a further full north king step
    regains the earlier rank. Otherwise White did not advance north,
    so the original directional ledger, not just this window, decides
    whether the king step itself paid the unit. -/
theorem outerNearKing {n : ℕ} {x y : ℤ} {flip : Bool} {U : P4} (room : LaneRoom n x y)
    (m : WMove n (mark x y flip (-1,2)) (mark x y flip (1,1)) (mark x y flip (0,4))
      U (mark x y flip (1,1))) :
    (∃ F, BMove n U (mark x y flip (1,1)) (mark x y flip (0,4)) F ∧ F.2=y+3) ∨
      U.2≤y+2 ∧
      BMove n U (mark x y flip (1,1)) (mark x y flip (0,4)) (mark x y flip (-1,4)) := by
  obtain ⟨u,rfl⟩ := unMark x y flip U
  have mv : KAdj (-1,2) u := markAdj.mp (sameQueenKing m).1
  have away : ¬KAdj u (0,4) := fun h => (sameQueenKing m).2.2 (markAdj.mpr h)
  simp [KAdj,abs_le,Prod.ext_iff] at mv away
  by_cases e : u.2=3
  · have q : u=(-2,3) := by simp [Prod.ext_iff]; omega
    subst u
    exact Or.inl ⟨mark x y flip (0,3),edgeInward (markOn room (by decide) (by decide))
      (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega),rfl⟩
  · have rank : u.2≤2 := by omega
    have sep : Apart u (-1,4) := by simp [Apart]; omega
    exact Or.inr ⟨by simp [mark,hand,tile]; omega,
      edgeInward (markOn room (by decide) (by decide)) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) sep (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega)⟩

private theorem canLine {n : ℕ} {w q b Q : P4} (m : WMove n w q b w Q) :
    DefenseLine q Q ∧ Q≠b := by
  rcases m with ⟨_,_,adj,_⟩|⟨_,_,_,ne,r⟩
  · exact (adj.1 rfl).elim
  · refine ⟨?_,ne⟩
    by_contra fail
    apply centre_not_attacked (w:=w) fail
    obtain ⟨d,dd,k,hk,e,free⟩ := r
    exact ⟨d,dd,k,hk,e,fun j jl jh v => free j jl jh (Or.inl v)⟩

def nearThree : List P4 := [(1,3),(-1,4),(1,4)]

/-- The signed queen ray test at the only near unpaid node. It has just
    two exceptional landings. This covers arbitrarily distant queens
    without scanning a bigger board. -/
private theorem onlyTwoQueen (q : P4) (ray : DefenseLine (1,1) q) (ne : q≠(0,4)) :
    q=(1,2) ∨ q=(1,6) ∨ ∃ f, f∈nearThree ∧ (f=q ∨ ¬DefenseLine q f) := by
  by_contra no
  have covered (f : P4) (mem : f∈nearThree) : f≠q ∧ DefenseLine q f := by
    constructor
    · intro a
      exact no (Or.inr (Or.inr ⟨f,mem,Or.inl a⟩))
    · by_contra a
      exact no (Or.inr (Or.inr ⟨f,mem,Or.inr a⟩))
  have u := covered (1,3) (by decide)
  have l := covered (-1,4) (by decide)
  have r := covered (1,4) (by decide)
  simp [DefenseLine,Prod.ext_iff] at ray ne u l r no
  by_cases row : q.2=4 <;> omega

theorem outerNearQueen {n : ℕ} {x y : ℤ} {flip : Bool} {Q : P4} (room : LaneRoom n x y)
    (m : WMove n (mark x y flip (-1,2)) (mark x y flip (1,1)) (mark x y flip (0,4))
      (mark x y flip (-1,2)) Q) :
    (Q=mark x y flip (1,2) ∨ Q=mark x y flip (1,6)) ∨
      ∃ F, BMove n (mark x y flip (-1,2)) Q (mark x y flip (0,4)) F ∧
        (F=Q ∨ ∃ f∈nearThree, F=mark x y flip f) := by
  obtain ⟨q,rfl⟩ := unMark x y flip Q
  have ⟨ray,nq⟩ := canLine m
  have rule := onlyTwoQueen q (markLine.mp ray) (fun e => nq (markEq.mpr e))
  rcases rule with rfl|rfl|⟨f,mem,off⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · refine Or.inr ⟨mark x y flip f,?_,?_⟩
    · have h := mem
      simp only [nearThree,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;>
        exact edgeInward (markOn room (by decide) (by decide)) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) off
    · exact Or.inr ⟨f,mem,rfl⟩

/-- The tempting prior reply (0,4), rather than (-1,4), reopens the
    exact loss mechanism, with no banking before the new check. -/
structure WrongDetour (n : ℕ) (x y : ℤ) (flip : Bool) : Prop where
  k1 : MaskWhite n x y flip (-1,1) (1,1) (0,4) (-1,2) (1,1)
  b1 : MaskReplies n x y flip (-1,2) (1,1) (0,4) [(-1,4),(-1,5),(0,5)]
  q2 : MaskWhite n x y flip (-1,2) (1,1) (-1,4) (-1,2) (-1,3)
  b2 : MaskReplies n x y flip (-1,2) (-1,3) (-1,4) [(-2,5),(0,5)]
  k3l : MaskWhite n x y flip (-1,2) (-1,3) (-2,5) (-2,3) (-1,3)
  b3l : MaskReplies n x y flip (-2,3) (-1,3) (-2,5) [(-3,6),(-2,6)]
  k3r : MaskWhite n x y flip (-1,2) (-1,3) (0,5) (0,3) (-1,3)
  b3r : MaskReplies n x y flip (0,3) (-1,3) (0,5) [(0,6),(1,6)]

theorem wrongDetour {n : ℕ} {x y : ℤ} (room : LaneRoom n x (y+1))
    (zero : 0≤y) (flip : Bool) : WrongDetour n x y flip := by
  have on (f : P4) (px : -3≤f.1 ∧ f.1≤3) (py : 0≤f.2 ∧ f.2≤6) :
      OnBoard n (mark x y flip f) := by
    cases flip <;> simp [LaneRoom,OnBoard,mark,hand,tile] at * <;> omega
  refine ⟨playMask (by cases flip <;> decide) (on _ (by decide) (by decide)) (on _ (by decide) (by decide)),?_,
    playMask (by cases flip <;> decide) (on _ (by decide) (by decide)) (on _ (by decide) (by decide)),?_,
    playMask (by cases flip <;> decide) (on _ (by decide) (by decide)) (on _ (by decide) (by decide)),?_,
    playMask (by cases flip <;> decide) (on _ (by decide) (by decide)) (on _ (by decide) (by decide)),?_⟩
  · refine proveMask (by cases flip <;> decide) ?_
    intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact on _ (by decide) (by decide)
  all_goals
    refine proveMask (by cases flip <;> decide) ?_
    intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact on _ (by decide) (by decide)


/-- Re-seat the two exceptional queens in the detached phase. In the
    first case (0,5) and (-1,5) are partners. In the second (-1,5)
    and (-2,5) are partners. White is three ranks behind in both. -/
theorem exceptionalSeats {n : ℕ} {x y : ℤ} (room : LaneRoom n x (y+1))
    (base : 0≤y) (flip : Bool) :
    MaskReplies n x y flip (-1,2) (1,2) (0,4) [(-1,5),(0,5)] ∧
    MaskReplies n x y flip (-1,2) (1,6) (0,4) [(-1,5)] := by
  have on (f : P4) (lo : -1≤f.1 ∧ f.1≤0) (h : f.2=5) : OnBoard n (mark x y flip f) := by
    cases flip <;> simp [LaneRoom,OnBoard,mark,hand,tile] at * <;> omega
  constructor
  · refine proveMask (by cases flip <;> decide) ?_
    intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact on _ (by decide) rfl
  · refine proveMask (by cases flip <;> decide) ?_
    intro f mem
    simp only [List.mem_singleton] at mem
    subst f
    exact on _ (by decide) rfl

theorem detached2King {n : ℕ} {x y : ℤ} {flip : Bool} {U : P4} (room : LaneRoom n x y)
    (m : WMove n (mark x y flip (-1,2)) (mark x y flip (1,2)) (mark x y flip (0,5))
      U (mark x y flip (1,2))) :
    BMove n U (mark x y flip (1,2)) (mark x y flip (0,5)) (mark x y flip (-1,5)) := by
  obtain ⟨u,rfl⟩ := unMark x y flip U
  have mv : KAdj (-1,2) u := markAdj.mp (sameQueenKing m).1
  have z := abs_le.mp mv.2.2
  have h : Apart u (-1,5) := by simp [Apart] at z ⊢; omega
  exact edgeInward (markOn room (by decide) (by decide)) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) h (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega)

theorem detached6King {n : ℕ} {x y : ℤ} {flip : Bool} {U : P4} (room : LaneRoom n x y)
    (m : WMove n (mark x y flip (-1,2)) (mark x y flip (1,6)) (mark x y flip (-1,5))
      U (mark x y flip (1,6))) :
    BMove n U (mark x y flip (1,6)) (mark x y flip (-1,5)) (mark x y flip (-2,5)) := by
  obtain ⟨u,rfl⟩ := unMark x y flip U
  have mv : KAdj (-1,2) u := markAdj.mp (sameQueenKing m).1
  have z := abs_le.mp mv.2.2
  have h : Apart u (-2,5) := by simp [Apart] at z ⊢; omega
  exact edgeInward (markOn room (by decide) (by decide)) (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega) h (by simp [KAdj,abs_le,Prod.ext_iff,DefenseLine,Apart] <;> omega)

/-- Connect any early refund at depth g to the exact terminal ledger.
    A cut paid to zero does not remove the remaining depth obligation. -/
theorem terminalFromCut {s r j z j' z' : ℕ} {w b w' b' : P4}
    (face : trueDepth (2*s+9) b'=0) :
    3*((s:ℤ)+4)-1 ≤ (r:ℤ)+j'+z'+1 ↔
      unpaid s j z w b + trueDepth (2*s+9) b - ((z':ℤ)-z) -
        (pathDebt (center s) w' j' - pathDebt (center s) w j) ≤
          (r:ℤ)-((s:ℤ)+6)+endRoom s w' := by
  rw [exactTarget (w:=w') face]
  unfold unpaid
  rw [face]
  omega

#print axioms outerBetterKing
#print axioms outerNearKing
#print axioms outerNearQueen
#print axioms wrongDetour
#print axioms exceptionalSeats
#print axioms detached2King
#print axioms detached6King
#print axioms terminalFromCut
end OMA.S_oeis_a225551.SolLower9
