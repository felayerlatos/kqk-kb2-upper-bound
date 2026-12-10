import L81Game
import L81PumpTiles
import L71Geo

namespace OMA.S_oeis_a225551.SolLower81
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Mouth81 (n r : ℕ) (O : P45) (F : R45) : Prop :=
  F .south=O.2-2 ∧ F .west+4≤O.1 ∧ F .east+4≤(n:ℤ)-1-O.1 ∧
    F .north+4≤(n:ℤ)-1-O.2 ∧ ∀ s, 2*(r:ℤ)+1≤F s

def roll81 (O : P45) (e : ℤ) : P45 := add45 O (2*e,-2)

local macro "g81r" : tactic =>
  `(tactic| (simp [roll81,Room81,Mouth81,Window81,OnBoard,KAdj,Apart,abs_le,close57,
    Prod.ext_iff,shapeQ81,add45,sub45,DefenseLine,sideDist42,dec68,pay81,floors45,width45] at * <;> omega))

theorem mouthRoom81 {n r : ℕ} {O : P45} {F : R45} (rpos : 1≤r) (h : Mouth81 n r O F) :
    Room81 n O := by
  have w := h.2.2.2.2 .west
  have e := h.2.2.2.2 .east
  have s := h.2.2.2.2 .south
  have t := h.2.2.2.2 .north
  g81r

/-- The actual translation advances two rows south. After the two
layers are paid, all THREE transverse/north reserves weakly grow.
The thickness test is only needed before another cycle. -/
theorem shiftedMouth81 {n r : ℕ} {e : ℤ} {O : P45} {F : R45}
    (dir : e= -1 ∨ e=1) (h : Mouth81 n (r+1) O F) :
    Mouth81 n r (roll81 O e) (pay81 F) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases dir with rfl|rfl <;> g81r
  · rcases dir with rfl|rfl <;> g81r
  · rcases dir with rfl|rfl <;> g81r
  · rcases dir with rfl|rfl <;> g81r
  · intro s
    have d := h.2.2.2.2 s
    g81r

theorem mouthHold81 {n r k : ℕ} {e : ℤ} {O w : P45} {F : R45}
    (h : Mouth81 n r O F) (dir : e= -1 ∨ e=1) :
    Keep45 n (floors45 n F) (add45 O shapeQ81) k w (add45 O (e,-1)) := by
  have nn (s : Side42) : 0≤F s := by have g := h.2.2.2.2 s; omega
  rcases dir with rfl|rfl
  · let S : List P45 := [(-3,-1),(-3,0),(-2,-2),(-2,0),(-1,-2),(-1,-1)]
    have shape : Static61 shapeQ81 S := reserveCertified69 (by decide)
    have pane (a : P45) (sa : a∈S) : floors45 n F (add45 O a) := by
      simp [S] at sa
      rcases sa with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g81r
    exact keepTranslated71 nn shape pane (by decide)
  · let S : List P45 := [(3,-1),(3,0),(2,-2),(2,0),(1,-2),(1,-1)]
    have shape : Static61 shapeQ81 S := reserveCertified69 (by decide)
    have pane (a : P45) (sa : a∈S) : floors45 n F (add45 O a) := by
      simp [S] at sa
      rcases sa with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g81r
    exact keepTranslated71 nn shape pane (by decide)

private theorem mouthRound81 {n r k z p : ℕ} {e : ℤ} {O : P45} {F M R : R45}
    (dir : e= -1 ∨ e=1) (h : Mouth81 n (r+1) O F)
    (bill : Bill68 M F R z p) (sat : Sat72 R z p .south) (more : 1≤k) :
    let O' := roll81 O e
    Block72 n k z p M F R (add45 O' (0,2)) (add45 O shapeQ81) (add45 O' shapeQ81) O' .south ∧
    StockMount68 n k (pay81 F) (add45 O' (0,2)) (add45 O' shapeQ81) O' := by
  dsimp only
  let B := roll81 O e
  have wb : add45 O (2*e,0)=add45 B (0,2) := by dsimp [B]; g81r
  have qb : add45 O (2*e,-1)=add45 B shapeQ81 := by dsimp [B]; g81r
  have m := stepSlide81 (mouthRoom81 (by omega : 1≤r+1) h) dir
  rw [wb,qb] at m
  have d : ∀ s, 2≤F s := by intro s; have v := h.2.2.2.2 s; omega
  have width : width45 n F := by g81r
  have debt : OneDebt70 n F .south B := by
    constructor
    · intro a
      rcases dir with rfl|rfl <;> cases a <;> dsimp [B] <;> g81r
    · intro a ne
      rcases dir with rfl|rfl <;> cases a <;> (first | contradiction | (dsimp [B]; g81r))
  have ne : add45 B shapeQ81≠B := by g81r
  have away : Apart (add45 B (0,2)) B := by g81r
  have sold : Mount68 n k (dec68 F (some .south)) (add45 B (0,2)) (add45 B shapeQ81) B := by
    obtain ⟨f,rep,res⟩ := payChosen70 (k:=k) d width debt ne away
    exact ⟨f,rep,res.imp id (fun z => z.2)⟩
  have noOther {a : Option Side42} (ne : a≠some .south) :
      ¬Mount68 n k (dec68 F a) (add45 B (0,2)) (add45 B shapeQ81) B := by
    apply oneTurnWall81 more
    have bb : B.2=O.2-2 := by dsimp [B]; g81r
    simp [dec68,ne,bb,h.1]
  exact ⟨⟨m,bill,sat,sold,noOther (by decide),fun a dis => noOther (by simpa using dis)⟩,
    payStock68 d width debt.1 ne away⟩

/-- At the compulsory quote the wake-up point is the next copy,
regardless of which diagonal reply Black chooses. Eight real
White turns per block is a sufficient clock, including the new Q. -/
theorem repeatMouth81 {n r k z p : ℕ} {e : ℤ} {O : P45} {F M R : R45}
    (dir : e= -1 ∨ e=1) (h : Mouth81 n r O F)
    (bill : Bill68 M F R z p) (sat : Sat72 R z p .south)
    (clock : 8*r+1≤k) :
    FeeGame81 n M R r k z p F (add45 O (0,2)) (add45 O shapeQ81) (add45 O (e,-1)) := by
  induction r generalizing k z p e O F with
  | zero => exact .stop (by omega) bill
  | succ r ih =>
    have push : Push81 e 7 (0,2) (e,-1) := by
      rcases dir with rfl|rfl
      · exact leftPump81
      · exact rightPump81
    have go : ∀ i, 8*r+2≤i →
        FeeGame81 n M R (r+1) i z p F (add45 O (2*e,0)) (add45 O shapeQ81) (add45 O (2*e,-2)) := by
      intro i cap
      cases i with
      | zero => omega
      | succ i =>
        let O' := roll81 O e
        have w := shiftedMouth81 dir h
        have P := mouthRound81 (k:=i) dir h bill sat (by omega)
        change Block72 n i z p M F R (add45 O' (0,2)) (add45 O shapeQ81) (add45 O' shapeQ81) O' .south ∧
          StockMount68 n i (pay81 F) (add45 O' (0,2)) (add45 O' shapeQ81) O' at P
        have s : Sat72 R (z+1) (p+1) .south := by simp [Sat72] at sat ⊢; omega
        have nextBill := billClose68 bill
        have W : add45 O (2*e,0)=add45 O' (0,2) := by dsimp [O']; g81r
        rw [W]
        change FeeGame81 n M R (r+1) (i+1) z p F (add45 O' (0,2)) (add45 O shapeQ81) O'
        refine .paid P.1 P.2 ?_ ?_
        · intro f m
          rcases mouthMenu81 m with f0|f0 <;> rw [f0] <;> g81r
        · intro f m _
          rcases mouthMenu81 m with f0|f0
          · rw [f0]
            exact ih (Or.inl rfl) w nextBill s (by omega)
          · rw [f0]
            exact ih (Or.inr rfl) w nextBill s (by omega)
    exact throughPush81 (mouthRoom81 (by omega : 1≤r+1) h) h.1 push (by omega) go

#print axioms mouthHold81
#print axioms shiftedMouth81
#print axioms repeatMouth81
end OMA.S_oeis_a225551.SolLower81
