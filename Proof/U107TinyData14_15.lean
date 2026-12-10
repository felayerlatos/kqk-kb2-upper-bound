import U107TinyData14_04
import U107TinyData14_05
import U107TinyData14_08
import U107TinyData14_09
import U107TinyData14_10
import U91Base
import U93Rows1201
import U93Rows1202
import U96Foot1200

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_690 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5079 g))

theorem tinyNode107_14_691 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_692 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(1,2))
    (children:=[(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_433 room, True.intro⟩

theorem tinyNode107_14_693 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5085 g))

theorem tinyNode107_14_694 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_223 room) (by decide)), tinyNode107_14_432 room, (liftBudget (tinyNode107_14_224 room) (by decide)), True.intro⟩

theorem tinyNode107_14_695 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(1,2))
    (children:=[(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_433 room, True.intro⟩

theorem tinyNode107_14_696 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_230 room) (by decide)), tinyNode107_14_437 room, (liftBudget (tinyNode107_14_231 room) (by decide)), tinyNode107_14_438 room, True.intro⟩

theorem tinyNode107_14_697 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(1,2))
    (children:=[(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_433 room, True.intro⟩

theorem tinyNode107_14_698 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5147 g))

theorem tinyNode107_14_699 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3359 g))

theorem tinyNode107_14_700 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-11,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5154 g))

theorem tinyNode107_14_701 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (2,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(0,2))
    (children:=[(-3,0),(-3,1),(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_430 room, tinyNode107_14_431 room, (liftBudget (tinyNode107_14_222 room) (by decide)), True.intro⟩

theorem tinyNode107_14_702 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_228 room) (by decide)), tinyNode107_14_435 room, (liftBudget (tinyNode107_14_229 room) (by decide)), True.intro⟩

theorem tinyNode107_14_703 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_250 room) (by decide)), tinyNode107_14_443 room, tinyNode107_14_444 room, True.intro⟩

theorem tinyNode107_14_704 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1082 g))

theorem tinyNode107_14_705 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7))
    (children:=[(-1,4),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_413 room, (liftBudget (tinyNode107_14_213 room) (by decide)), True.intro⟩

theorem tinyNode107_14_706 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-8,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2840 g))

theorem tinyNode107_14_707 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,7)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3106 g))

theorem tinyNode107_14_708 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3107 g))

theorem tinyNode107_14_709 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5088 g))

theorem tinyNode107_14_710 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3098 g))

theorem tinyNode107_14_711 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-3,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5093 g))

theorem tinyNode107_14_712 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5094 g))

theorem tinyNode107_14_713 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_714 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2996 g))

theorem tinyNode107_14_715 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (1,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-4,3))
    (children:=[(-1,1),(0,1),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_448 room, tinyNode107_14_450 room, (liftBudget (tinyNode107_14_253 room) (by decide)), tinyNode107_14_452 room, True.intro⟩

theorem tinyNode107_14_716 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-4,3))
    (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_448 room, tinyNode107_14_449 room, (liftBudget (tinyNode107_14_252 room) (by decide)), tinyNode107_14_451 room, (liftBudget (tinyNode107_14_253 room) (by decide)), tinyNode107_14_452 room, tinyNode107_14_453 room, True.intro⟩

theorem tinyNode107_14_717 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (1,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-4,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_448 room, tinyNode107_14_449 room, tinyNode107_14_450 room, tinyNode107_14_452 room, tinyNode107_14_453 room, True.intro⟩

theorem tinyNode107_14_718 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_454 room, tinyNode107_14_455 room, tinyNode107_14_456 room, tinyNode107_14_457 room, True.intro⟩

theorem tinyNode107_14_719 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (3,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(2,3))
    (children:=[(-3,0),(-3,1),(-3,2),(-2,0),(-2,2),(-1,1),(-1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_255 room) (by decide)), tinyNode107_14_462 room, tinyNode107_14_463 room, (liftBudget (tinyNode107_14_256 room) (by decide)), tinyNode107_14_465 room, tinyNode107_14_466 room, tinyNode107_14_467 room, True.intro⟩

theorem tinyNode107_14_720 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5305 g))

theorem tinyNode107_14_721 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3368 g))

theorem tinyNode107_14_722 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,9)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3124 g))

theorem tinyNode107_14_723 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_724 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

theorem tinyNode107_14_725 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_726 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_727 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,4)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(-6,2))
    (children:=[(-4,1),(-3,0),(-2,0),(-2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_469 room, (liftBudget (tinyNode107_14_258 room) (by decide)), (liftBudget (tinyNode107_14_259 room) (by decide)), tinyNode107_14_470 room, True.intro⟩

theorem tinyNode107_14_728 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(-4,2))
    (children:=[(-3,0),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_262 room) (by decide)), (liftBudget (tinyNode107_14_263 room) (by decide)), tinyNode107_14_473 room, True.intro⟩

theorem tinyNode107_14_729 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5038 g))

theorem tinyNode107_14_730 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5048 g))

theorem tinyNode107_14_731 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5049 g))

theorem tinyNode107_14_732 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,2)) (tr a (-3,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(-4,2))
    (children:=[(-2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_472 room, True.intro⟩

theorem tinyNode107_14_733 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,2)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(-5,2))
    (children:=[(-4,0),(-2,0),(-2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_260 room) (by decide)), (liftBudget (tinyNode107_14_261 room) (by decide)), tinyNode107_14_471 room, True.intro⟩

theorem tinyNode107_14_734 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5114 g))

theorem tinyNode107_14_735 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5115 g))

#print axioms tinyNode107_14_735
end OMA.S_oeis_a225551.SolUpper107
