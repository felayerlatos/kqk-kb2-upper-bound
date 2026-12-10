import L72Root

namespace OMA.S_oeis_a225551.SolLower72
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
open private prefixStart68 from L68Root
set_option linter.unnecessarySeqFocus false

local macro "num72" : tactic =>
  `(tactic| (simp [loc72,pt71,uf71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,sideDist42,dec68] at * <;> omega))

def interceptShelf72 : List P45 := [(-4,-4),(-4,-3),(-3,-5),(-3,-3),(-2,-5),(-2,-4)]
def earlyShelf72 : List P45 := [(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]

/-- No change of actual Black reply at the first sale. A distinct
certified region containing that same square preserves physical
stock throughout *all* intervening King moves. -/
theorem saleSponsor72 {l k : ℕ} {w : P45} (size : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => frame172 l s+1))
      (soldQ72 l) k w (soldB72 l) := by
  have st := reserveCertified69 (by decide : reserveCheck69 (-1,-2) interceptShelf72=true)
  have fit (p : P45) (mem : p∈interceptShelf72) :
      floors45 (2*l+1) (fun s => frame172 l s+1) (loc72 l p) := by
    simp [interceptShelf72] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num72
  exact keepTranslated71 (by intro s; cases s <;> num72) st fit (by decide : ((-3,-5):P45)∈interceptShelf72)

/-- The very surcharge that causes saturation was optional: the
same reply and stronger reserve also give the ordinary Mount.
Such a Mount need not provide physical stock above its own floor. -/
theorem optionalSale72 {l k : ℕ} (size : 9≤l) :
    Mount68 (2*l+1) k (dec68 (frame072 l) none) (soldW72 l) (soldQ72 l) (unsoldB72 l) := by
  have rep := (saleReply72 size).1
  have held := saleSponsor72 (k:=k) (w:=soldW72 l) size
  refine ⟨_,rep,Or.inr (weakenKeep72 ?_ held)⟩
  intro f hot s
  have v := hot s
  cases s <;> num72

/-- On the actual first contact the same root branch already admits
a stock sponsor. It can steer the FIRST postcontact Queen into an
ordinary remount, no matter how long White initially uses the King
and independently of the Queen's destination. -/
theorem contactSponsor72 {l k : ℕ} (size : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => frame072 l s+1))
      (cyQ71 l) k (cyW71 l) (cyB71 l) := by
  have st := reserveCertified69 (by decide : reserveCheck69 (3,2) earlyShelf72=true)
  have fit (p : P45) (mem : p∈earlyShelf72) :
      floors45 (2*l+1) (fun s => frame072 l s+1) (loc72 l p) := by
    simp [earlyShelf72] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num72
  exact keepTranslated71 (by intro s; num72) st fit (by decide : ((2,0):P45)∈earlyShelf72)

theorem ordinaryAtContact72 {l T : ℕ} (size : 9≤l)
    (win : Win (2*l+1) T (cyW71 l) (cyQ71 l) (cyB71 l)) :
    Nonempty (DonorExit71 (2*l+1) T (cyW71 l) (cyQ71 l) (cyB71 l)
      (frame072 l) (frame072 l) (fun _ => 0) 0 0) := by
  have d : ∀ s, 2≤frame072 l s := by intro s; num72
  have wide : width45 (2*l+1) (frame072 l) := by unfold width45; num72
  have book : Bill68 (frame072 l) (frame072 l) (fun _ => 0) 0 0 := by simp [Bill68,total68]
  exact sponsorExit71 d wide (contactSponsor72 size) book (rootStart72 size) win

structure RepairExit72 (l T : ℕ) where
  j : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  root : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l+4+j) 3 w q b
  time : l-1+delay72 l+4+j+3+k=l+delay72 l+5+T
  bill : Bill68 (frame072 l) (dec68 (frame172 l) none) book172 2 0
  cleared : ∀ s, ¬Sat72 book172 2 0 s
  warm : Warm70 (2*l+1) k (dec68 (frame172 l) none) w q b
  start : Start (2*l+1) w q b
  win : Win (2*l+1) k w q b

/-- On the original line to the first optional sale, preserve the
same one-face bill if it has already been chosen. Before seeing
any of White's later moves, select the better Keep at the same
square. At the next true Queen turn the ordinary price increments
N, clearing the sole saturation. T is the exact remaining clock
after the first sale's Black reply. -/
theorem rootedRepair72 {l T : ℕ} (size : 9≤l)
    (all : ∀ f, BMove (2*l+1) (soldW72 l) (soldQ72 l) (unsoldB72 l) f →
      f≠soldQ72 l ∧ Win (2*l+1) T (soldW72 l) (soldQ72 l) f) :
    Nonempty (RepairExit72 l T) := by
  have before := bankRoot72 (preSaleBank72 size)
  have atPre := prefixStart68 (rootStart72 size) before
  have rep := (saleReply72 size).1
  obtain ⟨noc,win⟩ := all _ rep
  have m := saleMove72 size
  have live := stepStart atPre m rep noc
  have deep : ∀ s, 2≤frame172 l s := by intro s; cases s <;> num72
  have wide : width45 (2*l+1) (frame172 l) := by unfold width45; num72
  obtain ⟨exit⟩ := sponsorExit71 deep wide (saleSponsor72 size) (bookSale72 (l:=l)).1 live win
  have pre := joinTrace70 (rootContact72 size) (bankRoot72 (atSale72 size))
  have trail := joinTrace70 pre exit.line
  have ts := exit.time
  have clear (s : Side42) : ¬Sat72 book172 2 0 s := by
    cases s <;> simp [Sat72,book172,bump68]
  refine ⟨⟨exit.j,exit.k,exit.w,exit.q,exit.b,trail,?_,exit.bill,clear,exit.warm,exit.start,exit.win⟩⟩
  omega

#print axioms saleSponsor72
#print axioms optionalSale72
#print axioms contactSponsor72
#print axioms ordinaryAtContact72
#print axioms rootedRepair72
end OMA.S_oeis_a225551.SolLower72