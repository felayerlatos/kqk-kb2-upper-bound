module
public import L9Frame
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower9
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower7 SolLower8
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def hand (flip : Bool) (p : P4) : P4 := (if flip then -p.1 else p.1,p.2)
def mark (x y : ℤ) (flip : Bool) (p : P4) : P4 := tile (x,y) (hand flip p)

def LaneRoom (n : ℕ) (x y : ℤ) : Prop :=
  3≤x ∧ x+3<n ∧ 0≤y ∧ y+5<n

theorem markOn {n : ℕ} {x y : ℤ} {flip : Bool} {p : P4} (room : LaneRoom n x y)
    (px : -3≤p.1 ∧ p.1≤3) (py : 0≤p.2 ∧ p.2≤5) : OnBoard n (mark x y flip p) := by
  cases flip <;> simp [mark,hand,tile,OnBoard,LaneRoom] at * <;> omega

abbrev MaskWhite (n : ℕ) (x y : ℤ) (flip : Bool) (w q b W Q : P4) : Prop :=
  WMove n (mark x y flip w) (mark x y flip q) (mark x y flip b)
    (mark x y flip W) (mark x y flip Q)

def MaskReplies (n : ℕ) (x y : ℤ) (flip : Bool) (w q b : P4) (rs : List P4) : Prop :=
  ∀ f, BMove n (mark x y flip w) (mark x y flip q) (mark x y flip b) f ↔
    ∃ p, p∈rs ∧ f=mark x y flip p

def shapesOK (flip : Bool) (w q b : P4) (rs : List P4) : Bool :=
  let actual := localReplies (hand flip w) (hand flip q) (hand flip b)
  let listed := rs.map (hand flip)
  actual.all (fun f => decide (f∈listed)) && listed.all (fun f => decide (f∈actual))

theorem proveMask {n : ℕ} {x y : ℤ} {flip : Bool} {w q b : P4} {rs : List P4}
    (ok : shapesOK flip w q b rs=true) (on : ∀ f∈rs, OnBoard n (mark x y flip f)) :
    MaskReplies n x y flip w q b rs := by
  simp only [shapesOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro f
  rw [show mark x y flip w=tile (x,y) (hand flip w) by rfl,
      show mark x y flip q=tile (x,y) (hand flip q) by rfl,
      show mark x y flip b=tile (x,y) (hand flip b) by rfl,realTileReplies]
  constructor
  · rintro ⟨z,mem,eq,_⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (ok.1 z mem)
    exact ⟨p,hp,eq⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨hand flip p,ok.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩),rfl,on p hp⟩

theorem playMask {n : ℕ} {x y : ℤ} {flip : Bool} {w q b W Q : P4}
    (ok : StraightTurn.whiteOK motifBox (hand flip w) (hand flip q) (hand flip b)
      (hand flip W) (hand flip Q)=true)
    (wo : OnBoard n (mark x y flip W)) (qo : OnBoard n (mark x y flip Q)) :
    MaskWhite n x y flip w q b W Q :=
  tileWhite wo qo ok

theorem maskHit {n : ℕ} {x y : ℤ} {flip : Bool} {w q b p : P4} {rs : List P4}
    (all : MaskReplies n x y flip w q b rs) (mem : p∈rs) :
    BMove n (mark x y flip w) (mark x y flip q) (mark x y flip b) (mark x y flip p) :=
  (all _).mpr ⟨p,mem,rfl⟩

/-- All replies in the aligned second-loss gadget. At the first king
    step, two choices already fall one rank. The other must undergo
    the diagonal queen check and the matching king step. -/
structure Aligned (n : ℕ) (x y : ℤ) (flip : Bool) : Prop where
  k1 : MaskWhite n x y flip (0,0) (1,0) (0,3) (-1,1) (1,0)
  b1 : MaskReplies n x y flip (-1,1) (1,0) (0,3) [(-1,3),(-1,4),(0,4)]
  q2 : MaskWhite n x y flip (-1,1) (1,0) (-1,3) (-1,1) (-1,2)
  b2 : MaskReplies n x y flip (-1,1) (-1,2) (-1,3) [(-2,4),(0,4)]
  k3l : MaskWhite n x y flip (-1,1) (-1,2) (-2,4) (-2,2) (-1,2)
  b3l : MaskReplies n x y flip (-2,2) (-1,2) (-2,4) [(-3,5),(-2,5)]
  k3r : MaskWhite n x y flip (-1,1) (-1,2) (0,4) (0,2) (-1,2)
  b3r : MaskReplies n x y flip (0,2) (-1,2) (0,4) [(0,5),(1,5)]

theorem aligned {n : ℕ} {x y : ℤ} (room : LaneRoom n x y) (flip : Bool) :
    Aligned n x y flip := by
  refine ⟨playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_,playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_,playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_,playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_⟩
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact markOn room (by decide) (by decide)
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact markOn room (by decide) (by decide)
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact markOn room (by decide) (by decide)
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact markOn room (by decide) (by decide)

/-- The staggered seat is a real escape from repeating this particular
    gadget. The same checking continuation lets Black bank the queen
    turn at the same depth. A different check need not bank yet. -/
structure Staggered (n : ℕ) (x y : ℤ) (flip : Bool) : Prop where
  k1 : MaskWhite n x y flip (0,0) (1,0) (-1,3) (-1,1) (1,0)
  b1 : MaskReplies n x y flip (-1,1) (1,0) (-1,3) [(-2,4),(-1,4),(0,3),(0,4)]
  q2 : MaskWhite n x y flip (-1,1) (1,0) (0,3) (-1,1) (-1,2)
  b2 : MaskReplies n x y flip (-1,1) (-1,2) (0,3) [(0,4),(1,3)]
  qDetour : MaskWhite n x y flip (-1,1) (1,0) (0,3) (-1,1) (1,1)
  bDetour : MaskReplies n x y flip (-1,1) (1,1) (0,3) [(-1,4),(0,4)]

theorem staggered {n : ℕ} {x y : ℤ} (room : LaneRoom n x y) (flip : Bool) :
    Staggered n x y flip := by
  refine ⟨playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_,playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_,playMask (by cases flip <;> decide) (markOn room (by decide) (by decide)) (markOn room (by decide) (by decide)),?_⟩
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact markOn room (by decide) (by decide)
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact markOn room (by decide) (by decide)
  · refine proveMask (by cases flip <;> decide) ?_
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact markOn room (by decide) (by decide)

/-- If White uses the other checking placement in Staggered, the next
    king turn cannot take another free layer from this actual reply. -/
theorem staggeredKingSeat {n : ℕ} {x y : ℤ} {flip : Bool} {U : P4} (room : LaneRoom n x y)
    (m : WMove n (mark x y flip (-1,1)) (mark x y flip (1,1)) (mark x y flip (0,4))
      U (mark x y flip (1,1))) :
    BMove n U (mark x y flip (1,1)) (mark x y flip (0,4)) (mark x y flip (-1,4)) := by
  have step := (sameQueenKing m).1
  apply replyOffRay (markOn room (by decide) (by decide))
  · cases flip <;> simp [mark,hand,tile,KAdj,abs_le,Prod.ext_iff]
  · simp [KAdj,abs_le] at step
    unfold Apart
    simp [mark,hand,tile] at * <;> omega
  · cases flip <;> simp [mark,hand,tile,DefenseLine] <;> omega

#print axioms aligned
#print axioms staggered
#print axioms staggeredKingSeat
end OMA.S_oeis_a225551.SolLower9
