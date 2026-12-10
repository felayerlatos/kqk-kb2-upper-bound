import U107TinyData14_02
import U107TinyData14_03
import U107TinyData14_04
import U107TinyData14_05
import U107TinyData14_06
import U107TinyData14_09
import U107TinyData14_10
import U107TinyData14_11
import U91Base
import U93Rows1200
import U93Rows1201
import U93Rows1202

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_736 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(1,3))
    (children:=[(-2,1),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_534 room, (liftBudget (tinyNode107_14_160 room) (by decide)), tinyNode107_14_536 room, True.intro⟩

theorem tinyNode107_14_737 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5387 g))

theorem tinyNode107_14_738 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_107 room) (by decide)), tinyNode107_14_425 room, True.intro⟩

theorem tinyNode107_14_739 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5119 g))

theorem tinyNode107_14_740 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_474 room, tinyNode107_14_475 room, (liftBudget (tinyNode107_14_267 room) (by decide)), True.intro⟩

theorem tinyNode107_14_741 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_274 room) (by decide)), tinyNode107_14_480 room, (liftBudget (tinyNode107_14_275 room) (by decide)), tinyNode107_14_482 room, True.intro⟩

theorem tinyNode107_14_742 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(2,3))
    (children:=[(-3,0),(-3,1),(-2,1),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_221 room) (by decide)), tinyNode107_14_427 room, tinyNode107_14_428 room, tinyNode107_14_429 room, True.intro⟩

theorem tinyNode107_14_743 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_744 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_745 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

theorem tinyNode107_14_746 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5079 g))

theorem tinyNode107_14_747 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_748 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (1,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3))
    (children:=[(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_161 room) (by decide)), tinyNode107_14_542 room, True.intro⟩

theorem tinyNode107_14_749 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5085 g))

theorem tinyNode107_14_750 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_269 room) (by decide)), tinyNode107_14_479 room, (liftBudget (tinyNode107_14_270 room) (by decide)), True.intro⟩

theorem tinyNode107_14_751 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,4)) (tr a (1,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(4,2))
    (children:=[(0,0),(0,1),(1,1),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_278 room) (by decide)), tinyNode107_14_484 room, tinyNode107_14_485 room, tinyNode107_14_486 room, True.intro⟩

theorem tinyNode107_14_752 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(4,2))
    (children:=[(0,0),(0,1),(1,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_278 room) (by decide)), tinyNode107_14_484 room, (liftBudget (tinyNode107_14_279 room) (by decide)), tinyNode107_14_486 room, True.intro⟩

theorem tinyNode107_14_753 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_269 room) (by decide)), tinyNode107_14_479 room, (liftBudget (tinyNode107_14_270 room) (by decide)), True.intro⟩

theorem tinyNode107_14_754 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,2)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(-4,2))
    (children:=[(-3,0),(-2,1),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_262 room) (by decide)), tinyNode107_14_472 room, (liftBudget (tinyNode107_14_263 room) (by decide)), tinyNode107_14_473 room, True.intro⟩

theorem tinyNode107_14_755 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,2)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(-4,2))
    (children:=[(-3,0),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_262 room) (by decide)), (liftBudget (tinyNode107_14_263 room) (by decide)), tinyNode107_14_473 room, True.intro⟩

theorem tinyNode107_14_756 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-10,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5259 g))

theorem tinyNode107_14_757 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5286 g))

theorem tinyNode107_14_758 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5147 g))

theorem tinyNode107_14_759 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5287 g))

theorem tinyNode107_14_760 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_474 room, tinyNode107_14_475 room, (liftBudget (tinyNode107_14_267 room) (by decide)), True.intro⟩

theorem tinyNode107_14_761 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (4,4)) (tr a (2,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(4,2))
    (children:=[(1,0),(1,1),(3,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_279 room) (by decide)), tinyNode107_14_485 room, (liftBudget (tinyNode107_14_280 room) (by decide)), True.intro⟩

theorem tinyNode107_14_762 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (4,4)) (tr a (3,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(6,2))
    (children:=[(2,0),(2,1),(3,0),(4,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_281 room) (by decide)), tinyNode107_14_487 room, (liftBudget (tinyNode107_14_282 room) (by decide)), tinyNode107_14_488 room, True.intro⟩

theorem tinyNode107_14_763 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,11)) (tr a (1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5368 g))

theorem tinyNode107_14_764 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,11)) (tr a (1,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-8,10,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5369 g))

theorem tinyNode107_14_765 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,11)) (tr a (1,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_223 room) (by decide)), tinyNode107_14_432 room, (liftBudget (tinyNode107_14_224 room) (by decide)), True.intro⟩

theorem tinyNode107_14_766 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,11)) (tr a (2,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(2,2))
    (children:=[(-2,0),(-2,1),(-1,1),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_227 room) (by decide)), tinyNode107_14_434 room, tinyNode107_14_435 room, tinyNode107_14_436 room, True.intro⟩

theorem tinyNode107_14_767 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,11)) (tr a (2,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(2,2))
    (children:=[(-2,0),(-2,1),(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_227 room) (by decide)), tinyNode107_14_434 room, (liftBudget (tinyNode107_14_228 room) (by decide)), tinyNode107_14_436 room, True.intro⟩

theorem tinyNode107_14_768 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,11)) (tr a (2,2)) (tr a (1,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(2,2))
    (children:=[(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_436 room, True.intro⟩

theorem tinyNode107_14_769 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(0,5))
    (children:=[(-1,2),(-1,3),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_284 room) (by decide)), tinyNode107_14_491 room, (liftBudget (tinyNode107_14_285 room) (by decide)), tinyNode107_14_492 room, True.intro⟩

theorem tinyNode107_14_770 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-5,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1545 g))

theorem tinyNode107_14_771 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (0,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-5,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1545 g))

theorem tinyNode107_14_772 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_297 room) (by decide)), tinyNode107_14_497 room, tinyNode107_14_498 room, True.intro⟩

theorem tinyNode107_14_773 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,7))
    (children:=[(-1,4),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_441 room, (liftBudget (tinyNode107_14_235 room) (by decide)), True.intro⟩

theorem tinyNode107_14_774 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_500 room, tinyNode107_14_501 room, (liftBudget (tinyNode107_14_299 room) (by decide)), True.intro⟩

theorem tinyNode107_14_775 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2254 g))

theorem tinyNode107_14_776 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2255 g))

theorem tinyNode107_14_777 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_503 room, tinyNode107_14_504 room, tinyNode107_14_505 room, (liftBudget (tinyNode107_14_305 room) (by decide)), True.intro⟩

theorem tinyNode107_14_778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3376 g))

theorem tinyNode107_14_779 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3124 g))

theorem tinyNode107_14_780 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3125 g))

theorem tinyNode107_14_781 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3368 g))

#print axioms tinyNode107_14_781
end OMA.S_oeis_a225551.SolUpper107
