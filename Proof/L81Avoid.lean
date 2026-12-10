import L81Double
import L71Repair

namespace OMA.S_oeis_a225551.SolLower81
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74
open private prefixStart68 from L68Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev westBook81 : R45 := bump68 (fun _ => 0) .west
abbrev westReply81 (l : ℕ) := loc72 l (-4,-4)

local macro "w81" : tactic =>
  `(tactic| (simp [west81,westBook81,westReply81,loc72,pt71,orig38,shortW72,shortB72,shortQ72,soldQ72,
    soldB72,diagC69,add45,sub45,OnBoard,KAdj,Apart,abs_le,close57,DefenseLine,
    Prod.ext_iff,sideDist42,uf71,frame072,dec68,width45,bump68,total68,floors45] at * <;> omega))

theorem westSale81 {l k : ℕ} (room : 9≤l) :
    Bill68 (frame072 l) (west81 l) westBook81 1 0 ∧
    BMove (2*l+1) (soldW72 l) (soldQ72 l) (unsoldB72 l) (soldB72 l) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (west81 l)) (soldQ72 l) k (soldW72 l) (soldB72 l) := by
  have z : Bill68 (frame072 l) (frame072 l) (fun _ => 0) 0 0 := by simp [Bill68,total68]
  have b := billBump68 z (by decide : Side42.west≠.south) (by decide : (0:ℤ)≤0)
  exact ⟨b,(saleReply72 room).1,keepWest72 room⟩

/-- The West price was available at the SAME sale and SAME reply,
before observing this King move. For the actual attack path, a
different real reply reaches a warm pane and does not merely
declare the southern bookkeeping charge erased. -/
theorem westAvoid81 {l k : ℕ} (room : 9≤l) :
    BMove (2*l+1) (loc72 l shortW72) (soldQ72 l) (soldB72 l) (westReply81 l) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => west81 l s+1))
      (soldQ72 l) k (loc72 l shortW72) (westReply81 l) ∧
    ¬floors45 (2*l+1) (west81 l) (loc72 l shortB72) := by
  let S : List P45 := [(-5,-4),(-5,-3),(-4,-4),(-4,-3)]
  have shape : Static61 (-1,-2) S := reserveCertified69 (by decide)
  have fits (v : P45) (h : v∈S) : floors45 (2*l+1) (fun s => west81 l s+1) (loc72 l v) := by
    simp [S] at h
    rcases h with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> w81
  have reply := reply71 (l:=l) (x:=(-5)) (y:=(-6)) (a:=(-1)) (b:=(-2)) (c:=(-3)) (d:=(-5))
    (e:=(-4)) (f:=(-4)) (by w81) (by decide) (by decide) (by decide)
  refine ⟨?_,keepTranslated71 (by intro s; cases s <;> w81) shape fits (by decide),?_⟩
  · simpa [loc72,diagC69,add45,pt71,soldQ72,shortW72,soldB72,westReply81] using reply.1
  · intro h
    have s := h .south
    w81

/-- Through any legal King-only intervening choices on this
alternate line, its next actual Queen is ordinary on the same
book and on the same original residual horizon. -/
theorem westOrdinary81 {l T : ℕ} (room : 9≤l)
    (win : Win (2*l+1) T (loc72 l shortW72) (soldQ72 l) (westReply81 l)) :
    Nonempty (DonorExit71 (2*l+1) T (loc72 l shortW72) (soldQ72 l) (westReply81 l)
      (frame072 l) (west81 l) westBook81 1 0) := by
  have before := joinTrace70 (rootContact72 room) (bankRoot72 (atSale72 room))
  have m := (earlyThen72 room).1
  have r := (westAvoid81 (k:=T) room).1
  have nq : westReply81 l≠soldQ72 l := by w81
  have line := before.king m r nq
  have root := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by push_cast; omega) (by omega)
  have ready := prefixStart68 root line
  exact sponsorExit71 (by intro s; cases s <;> w81) (by w81)
    (westAvoid81 room).2.1 (westSale81 (k:=0) room).1 ready win

/-- No surcharge was needed at the launch at all. The SAME first
reply lies in the already verified West tile with the ordinary
four faces, so South is never saturated on that branch. This
excludes the first King entry of the pump immediately. -/
theorem plainSale81 {l k : ℕ} (room : 9≤l) :
    let G := dec68 (frame072 l) none
    Bill68 (frame072 l) G (fun _ => 0) 1 0 ∧
    BMove (2*l+1) (soldW72 l) (soldQ72 l) (unsoldB72 l) (soldB72 l) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) G) (soldQ72 l) k (soldW72 l) (soldB72 l) ∧
    ¬floors45 (2*l+1) G (loc72 l shortB72) := by
  dsimp only
  have old : Bill68 (frame072 l) (frame072 l) (fun _ => 0) 0 0 := by simp [Bill68,total68]
  have shape : Static61 (-1,-2) westShelf72 := reserveCertified69 (by decide)
  have fit (p : P45) (hp : p∈westShelf72) : floors45 (2*l+1) (dec68 (frame072 l) none) (loc72 l p) := by
    simp [westShelf72] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> w81
  have keep := keepTranslated71 (k:=k) (w:=soldW72 l) (by intro s; cases s <;> w81)
    shape fit (by decide : ((-3,-5):P45)∈westShelf72)
  refine ⟨billFree68 old,(saleReply72 room).1,keep,?_⟩
  intro h
  have u := h .south
  w81

#print axioms westSale81
#print axioms westAvoid81
#print axioms westOrdinary81
#print axioms plainSale81
end OMA.S_oeis_a225551.SolLower81
