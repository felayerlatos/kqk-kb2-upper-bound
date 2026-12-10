import L82Ranks

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g82k" : tactic =>
  `(tactic| (simp [loc72,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,
    abs_le,Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,width45] at * <;> omega))

def kingHigh82 (l : ℕ) (b : P45) : Prop := b=loc72 l (1,3) ∨ b=loc72 l (2,3)

/-- At this specific real trigger the two high seats can reply
inside L-2 only by going to the unheated corner (2,2). -/
theorem forcedKingCorner82 {l : ℕ} {b f : P45} (high : kingHigh82 l b)
    (rep : BMove (2*l+1) (loc72 l (0,1)) (1,0) b f)
    (floor : floors45 (2*l+1) (uf71 ((l:ℤ)-2)) f) : f=loc72 l (2,2) := by
  have near := rep.2.1
  have safe := rep.2.2.2.1
  have xe := floor .east
  have yn := floor .north
  rcases high with rfl|rfl <;> g82k

theorem kingCornerNotHot82 {l k : ℕ} (big : 9≤l) (one : 1≤k) :
    ¬Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-2))) (1,0) k
      (loc72 l (0,1)) (loc72 l (2,2)) := by
  intro keep
  cases k with
  | zero => omega
  | succ k =>
    have att : Attacked (loc72 l (0,2)) (1,0) (loc72 l (2,1)) := by
      refine ⟨(1,1),by decide,l+1,by omega,by g82k,?_⟩
      intro i _ _ h
      g82k
    have adj : KAdj (loc72 l (0,1)) (loc72 l (0,2)) := by g82k
    have no : loc72 l (0,2)≠((1,0):P45) := by g82k
    have far : Apart (loc72 l (0,2)) (loc72 l (2,2)) := by g82k
    obtain ⟨f,rep,answer⟩ := keepKing45 keep adj no far
    have near := rep.2.1
    have nc : f≠((1,0):P45) := by g82k
    have safe := rep.2.2.2.1
    have floor := keepAt45 (answer.resolve_left nc)
    have xe := floor .east
    have yn := floor .north
    have once : f=loc72 l (2,1) := by g82k
    exact (rep.2.2.2.2.resolve_left nc) (once.symm ▸ att)

theorem kingNewPane82 {l k : ℕ} {w : P45} (big : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-2))) (1,0) k w (loc72 l (1,2)) := by
  let q : P45 := (1-(l:ℤ),-(l:ℤ))
  have h := reserveCertified69 (by decide : reserveCheck69 (-8,-9) capPane82=true)
  have tile : Static61 q capPane82 := by
    refine ⟨?_,h.2⟩
    intro x mem
    simp [capPane82] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> dsimp [q] <;> g82k
  have feet (x : P45) (mem : x∈capPane82) :
      floors45 (2*l+1) (uf71 ((l:ℤ)-2)) (loc72 l x) := by
    simp [capPane82] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g82k
  have a := keepTranslated71 (k:=k) (w:=w) (O:=diagC69 l) (by intro s; g82k)
    tile feet (by decide : ((1,2):P45)∈capPane82)
  have eq : add45 (diagC69 l) q=(1,0) := by dsimp [q]; g82k
  rwa [eq] at a

/-- At the preceding White square BOTH high seats have this same
legal inward reply, before Black is told White's next move.
It prevents the named trigger itself and retains L-2 for every
later King-only run. This does not settle the better root clock. -/
theorem avoidKingTrigger82 {l k : ℕ} {b : P45} (big : 9≤l) (high : kingHigh82 l b) :
    BMove (2*l+1) (loc72 l (-1,0)) (1,0) b (loc72 l (1,2)) ∧
    ¬WMove (2*l+1) (loc72 l (-1,0)) (1,0) (loc72 l (1,2)) (loc72 l (0,1)) (1,0) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-2))) (1,0) k
      (loc72 l (-1,0)) (loc72 l (1,2)) := by
  have off : ¬DefenseLine (1,0) (loc72 l (1,2)) := by g82k
  refine ⟨⟨by g82k,?_,by g82k,by g82k,Or.inr (centre_not_attacked off)⟩,?_,kingNewPane82 big⟩
  · rcases high with rfl|rfl <;> g82k
  · rintro (K|Q)
    · have no := K.2.2.2.2.2
      g82k
    · have same := Q.1
      g82k

#print axioms forcedKingCorner82
#print axioms kingCornerNotHot82
#print axioms avoidKingTrigger82
end OMA.S_oeis_a225551.SolLower82
