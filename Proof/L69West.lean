import L69NW

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

def qWest69 : P45 := (-3,3)
def priceWest69 (s : Side42) : ℤ := twoMargin69 s+1+(if s=.west then 1 else 0)
def repayWestTile69 : List P45 :=
  [(-2,-1),(-2,0),(-2,1),(-1,-2),(-1,2),(0,-2),(0,2),(1,-2),(1,2),(2,-1),(2,2),(3,0),(3,2),(4,1),(4,2)]

theorem westPrice69 (n : ℕ) (O : P45) :
    frame69 n O priceWest69=dec68 (frame69 n O twoMargin69) (some .west) := by
  funext s
  cases s <;> simp [frame69,priceWest69,dec68] <;> omega

theorem nwKingMenu69 : replies69 (1,1) qTwo69 (-1,1) [(-2,0),(-2,1),(-2,2),(-1,2)]=true := by decide
theorem nwQMenu69 : replies69 (1,1) qWest69 (-1,2) [(-2,1)]=true := by decide

theorem legalNwKing69 {n : ℕ} {O : P45} (room : Room69 n O) :
    WMove n (add45 O wNew69) (add45 O qTwo69) (nwSeat69 O) (add45 O (1,1)) (add45 O qTwo69) :=
  kingAt69 (w:=wNew69) (q:=qTwo69) (b:=(-1,1)) (U:=(1,1))
    (placed69 room (by decide)) (by decide) (by decide) (by decide) (by decide)

theorem westOnlyFloor69 {n : ℕ} {O f : P45}
    (rep : BMove n (add45 O (1,1)) (add45 O qTwo69) (nwSeat69 O) f)
    (frame : floors45 n (frame69 n O twoMargin69) f) :
    f=add45 O (-1,2) := by
  have step := classifyLocal69 nwKingMenu69 rep
  have e : sub45 O f=(-2,0) ∨ sub45 O f=(-2,1) ∨ sub45 O f=(-2,2) ∨ sub45 O f=(-1,2) := by
    simpa using step
  rcases e with h|h|h|h <;> have a := congrArg (add45 O) h <;> rw [addSub61] at a
  all_goals first
    | exact a
    | have z := frame .west
      simp [a,frame69,twoMargin69,sideDist42,add45] at z <;> omega

theorem legalWestQueen69 {n : ℕ} {O : P45} (room : Room69 n O) :
    WMove n (add45 O (1,1)) (add45 O qTwo69) (add45 O (-1,2)) (add45 O (1,1)) (add45 O qWest69) := by
  refine Or.inr ⟨rfl,placed69 room (by decide),?_,?_,(0,1),by decide,5,by decide,?_,?_⟩
  · simp [add45,qWest69,Prod.ext_iff]
  · simp [add45,qWest69,Prod.ext_iff]
  · simp [add45,qWest69,qTwo69,Prod.ext_iff] <;> omega
  · intro j lo hi block
    rcases block with W|B <;> simp [add45,qTwo69,Prod.ext_iff] at *

theorem westIsNecessary69 {n : ℕ} {O f : P45} {s : Side42}
    (rep : BMove n (add45 O (1,1)) (add45 O qWest69) (add45 O (-1,2)) f) :
    Stock68 n (dec68 (frame69 n O twoMargin69) (some s)) f ↔ s=.west := by
  constructor
  · intro stock
    have z := classifyLocal69 nwQMenu69 rep
    have h : sub45 O f=(-2,1) := by simpa using z
    have e := congrArg (add45 O) h
    rw [addSub61] at e
    have bad := stock .west
    by_contra contrad
    simp [e,contrad,dec68,frame69,twoMargin69,sideDist42,add45] at bad <;> omega
  · rintro rfl
    refine singleDebtRepayment69 rep.2.1 ?_ ?_
    · simp [frame69,twoMargin69,sideDist42,add45]
    · intro s ne
      cases s <;> simp_all [frame69,twoMargin69,sideDist42,add45] <;> omega

theorem westOrdinaryFails69 {n : ℕ} {O f : P45}
    (rep : BMove n (add45 O (1,1)) (add45 O qWest69) (add45 O (-1,2)) f) :
    ¬Stock68 n (dec68 (frame69 n O twoMargin69) none) f := by
  have z := classifyLocal69 nwQMenu69 rep
  have h : sub45 O f=(-2,1) := by simpa using z
  have e := congrArg (add45 O) h
  rw [addSub61] at e
  intro stock
  have bad := stock .west
  simp [e,dec68,frame69,twoMargin69,sideDist42,add45] at bad <;> omega

theorem westRepay69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    BMove n (add45 O (1,1)) (add45 O qWest69) (add45 O (-1,2)) (add45 O (-2,1)) ∧
    Stock68 n (dec68 (frame69 n O twoMargin69) (some .west)) (add45 O (-2,1)) ∧
    Keep45 n (floors45 n (dec68 (frame69 n O twoMargin69) (some .west))) (add45 O qWest69) k
      (add45 O (1,1)) (add45 O (-2,1)) := by
  have m := (allowedLocal69 nwQMenu69 (f:=(-2,1)) (by decide) (placed69 room (by decide))).1
  have hold := keepRelative69 (k:=k) (w:=(1,1)) (b:=(-2,1)) room
    (by decide : reserveCheck69 qWest69 repayWestTile69=true)
    (by decide : roomCheck69 priceWest69 repayWestTile69=true) (by decide)
  rw [westPrice69] at hold
  exact ⟨m,(westIsNecessary69 m).mpr rfl,hold⟩

theorem westRepayNextKing69 {n k : ℕ} {O U : P45} (room : Room69 n O)
    (king : KAdj (add45 O (1,1)) U) :
    BMove n U (add45 O qWest69) (add45 O (-2,1)) (add45 O (-2,0)) ∧
    Stock68 n (dec68 (frame69 n O twoMargin69) (some .west)) (add45 O (-2,0)) ∧
    Keep45 n (floors45 n (dec68 (frame69 n O twoMargin69) (some .west))) (add45 O qWest69) k
      U (add45 O (-2,0)) := by
  have w : ¬close57 (add45 O (-2,0)) U := by
    simp [KAdj,close57,add45,abs_le] at king ⊢
    omega
  have ray : ¬DefenseLine (add45 O qWest69) (add45 O (-2,0)) := by
    intro h
    have v := (rayShift61 O (add45 O qWest69) (-2,0)).2 h
    rw [subAdd61] at v
    exact (by decide : ¬DefenseLine qWest69 (-2,0)) v
  have adj : KAdj (add45 O (-2,1)) (add45 O (-2,0)) := by
    simp [KAdj,add45,Prod.ext_iff]
  have mv := (legalOff57 (placed69 room (by decide)) adj w ray).1
  have hold := keepRelative69 (k:=k) (w:=sub45 O U) (b:=(-2,0)) room
    (by decide : reserveCheck69 qWest69 repayWestTile69=true)
    (by decide : roomCheck69 priceWest69 repayWestTile69=true) (by decide)
  rw [addSub61,westPrice69] at hold
  refine ⟨mv,?_,hold⟩
  intro s
  cases s <;> simp [dec68,frame69,twoMargin69,sideDist42,add45] <;> omega

/-- The two named continuations after the first lost-stock King move.
This structure records both further actual White moves, not a universal
quantifier over the alternatives to those two White moves. -/
structure NamedDebit69 (n k : ℕ) (O : P45) (s : Side42) where
  f : P45
  middle : P45
  queen : P45
  endSeat : P45
  first : BMove n (add45 O wNew69) (add45 O qTwo69) O f
  king : WMove n (add45 O wNew69) (add45 O qTwo69) f (add45 O (1,1)) (add45 O qTwo69)
  second : BMove n (add45 O (1,1)) (add45 O qTwo69) f middle
  change : WMove n (add45 O (1,1)) (add45 O qTwo69) middle (add45 O (1,1)) queen
  third : BMove n (add45 O (1,1)) queen middle endSeat
  stock : Stock68 n (dec68 (frame69 n O twoMargin69) (some s)) endSeat
  hold : Keep45 n (floors45 n (dec68 (frame69 n O twoMargin69) (some s))) queen k (add45 O (1,1)) endSeat

theorem southPath69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    Nonempty (NamedDebit69 n k O .south) := by
  have r1 := (allowedLocal69 twoMenu69 (f:=(0,-1)) (by decide) (placed69 room (by decide))).1
  have r2 := (allowedLocal69 cornerFollowMenu69 (f:=(1,-1)) (by decide) (placed69 room (by decide))).1
  obtain ⟨r3,stock,hold⟩ := southRepay69 (k:=k) room
  exact ⟨⟨_,_,_,_,by simpa [add45] using r1,(mixedDelay69 room).1,r2,legalCornerQueen69 room,r3,stock,hold⟩⟩

theorem westPath69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    Nonempty (NamedDebit69 n k O .west) := by
  have r1 := (allowedLocal69 twoMenu69 (f:=(-1,1)) (by decide) (placed69 room (by decide))).1
  have r2 := (allowedLocal69 nwKingMenu69 (f:=(-1,2)) (by decide) (placed69 room (by decide))).1
  obtain ⟨r3,stock,hold⟩ := westRepay69 (k:=k) room
  exact ⟨⟨_,_,_,_,by simpa [add45,nwSeat69] using r1,legalNwKing69 room,r2,legalWestQueen69 room,r3,stock,hold⟩⟩

/-- For this pair of named threat continuations the first Black
response can be chosen using the current ledger, with no reset and
no selection after seeing the later Queen. Other White moves must
still be covered before treating this as a defensive invariant. -/
theorem namedBalance69 {n k z p : ℕ} {O : P45} {M R : R45}
    (room : Room69 n O) (bill : Bill68 M (frame69 n O twoMargin69) R z p) :
    ∃ s : Side42, Nonempty (NamedDebit69 n k O s) ∧
      Bill68 M (dec68 (frame69 n O twoMargin69) (some s)) (bump68 R s) (z+1) p := by
  by_cases cheap : R .south≤R .west
  · exact ⟨.south,southPath69 room,billBump68 bill (by decide) cheap⟩
  · exact ⟨.west,westPath69 room,billBump68 bill (by decide) (by omega : R .west≤R .south)⟩

#print axioms namedBalance69

#print axioms legalNwKing69
#print axioms westOnlyFloor69
#print axioms legalWestQueen69
#print axioms westOrdinaryFails69
#print axioms westIsNecessary69
#print axioms westRepay69
#print axioms westRepayNextKing69
end OMA.S_oeis_a225551.SolLower69