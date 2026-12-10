import U107TinyData14_03
import U107TinyData14_06
import U107TinyData14_07
import U107TinyData14_11
import U107TinyData14_12
import U91Base
import U93Rows1201
import U93Rows1202
import U93Rows1203

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_782 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3375 g))

theorem tinyNode107_14_783 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5305 g))

theorem tinyNode107_14_784 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-4,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5310 g))

theorem tinyNode107_14_785 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5074 g))

theorem tinyNode107_14_786 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3065 g))

theorem tinyNode107_14_787 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-3,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5075 g))

theorem tinyNode107_14_788 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5076 g))

theorem tinyNode107_14_789 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-3,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3103 g))

theorem tinyNode107_14_790 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3098 g))

theorem tinyNode107_14_791 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3099 g))

theorem tinyNode107_14_792 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3048 g))

theorem tinyNode107_14_793 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-2,5)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-2,3))
    (children:=[(0,0),(0,2),(1,2),(2,0),(2,1),(2,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_158 room) (by decide)), tinyNode107_14_525 room, tinyNode107_14_527 room, (liftBudget (tinyNode107_14_314 room) (by decide)), tinyNode107_14_528 room, tinyNode107_14_529 room, True.intro⟩

theorem tinyNode107_14_794 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-2,5)) (tr a (3,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(1,2))
    (children:=[(2,0),(4,0),(4,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_318 room) (by decide)), (liftBudget (tinyNode107_14_319 room) (by decide)), tinyNode107_14_533 room, True.intro⟩

theorem tinyNode107_14_795 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=false) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_796 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2996 g))

theorem tinyNode107_14_797 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-9,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5059 g))

theorem tinyNode107_14_798 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3017 g))

theorem tinyNode107_14_799 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (4,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=4) (m:=false) (c:=⟨-9,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6005 g))

theorem tinyNode107_14_800 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (4,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=4) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6014 g))

theorem tinyNode107_14_801 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (-1,4)) (tr a (4,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=4) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6015 g))

theorem tinyNode107_14_802 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-4) (m:=true) (c:=⟨-9,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6005 g))

theorem tinyNode107_14_803 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-4,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-4) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6014 g))

theorem tinyNode107_14_804 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-4,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-4) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6015 g))

theorem tinyNode107_14_805 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-9,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5059 g))

theorem tinyNode107_14_806 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3017 g))

theorem tinyNode107_14_807 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_808 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2996 g))

theorem tinyNode107_14_809 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-4,3))
    (children:=[(-1,1),(0,1),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_514 room, tinyNode107_14_516 room, (liftBudget (tinyNode107_14_310 room) (by decide)), tinyNode107_14_518 room, True.intro⟩

theorem tinyNode107_14_810 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-4,3))
    (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_514 room, tinyNode107_14_515 room, (liftBudget (tinyNode107_14_156 room) (by decide)), tinyNode107_14_517 room, (liftBudget (tinyNode107_14_310 room) (by decide)), tinyNode107_14_518 room, tinyNode107_14_519 room, True.intro⟩

theorem tinyNode107_14_811 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-4,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_514 room, tinyNode107_14_515 room, tinyNode107_14_516 room, tinyNode107_14_518 room, tinyNode107_14_519 room, True.intro⟩

theorem tinyNode107_14_812 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,9)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_317 room) (by decide)), tinyNode107_14_532 room, (liftBudget (tinyNode107_14_159 room) (by decide)), True.intro⟩

theorem tinyNode107_14_813 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,9)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-5,3))
    (children:=[(-2,1),(-2,2),(-1,1),(0,1),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_509 room, tinyNode107_14_510 room, tinyNode107_14_511 room, tinyNode107_14_512 room, tinyNode107_14_513 room, True.intro⟩

theorem tinyNode107_14_814 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_320 room) (by decide)), tinyNode107_14_535 room, (liftBudget (tinyNode107_14_160 room) (by decide)), True.intro⟩

theorem tinyNode107_14_815 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,5)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-1,2))
    (children:=[(-4,0),(-4,1),(-2,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_315 room) (by decide)), tinyNode107_14_531 room, (liftBudget (tinyNode107_14_316 room) (by decide)), True.intro⟩

theorem tinyNode107_14_816 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,5)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3))
    (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_321 room) (by decide)), tinyNode107_14_537 room, tinyNode107_14_538 room, tinyNode107_14_540 room, (liftBudget (tinyNode107_14_161 room) (by decide)), tinyNode107_14_541 room, True.intro⟩

theorem tinyNode107_14_817 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_520 room, tinyNode107_14_521 room, tinyNode107_14_522 room, tinyNode107_14_523 room, True.intro⟩

theorem tinyNode107_14_818 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5075 g))

theorem tinyNode107_14_819 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5076 g))

theorem tinyNode107_14_820 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3065 g))

theorem tinyNode107_14_821 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5074 g))

theorem tinyNode107_14_822 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5097 g))

theorem tinyNode107_14_823 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_524 room, tinyNode107_14_526 room, tinyNode107_14_527 room, True.intro⟩

theorem tinyNode107_14_824 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,2)) (tr a (2,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(4,2))
    (children:=[(1,0),(1,1),(2,1),(3,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_338 room) (by decide)), tinyNode107_14_563 room, tinyNode107_14_564 room, (liftBudget (tinyNode107_14_339 room) (by decide)), True.intro⟩

theorem tinyNode107_14_825 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,2)) (tr a (2,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(4,2))
    (children:=[(1,0),(1,1),(3,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_338 room) (by decide)), tinyNode107_14_563 room, (liftBudget (tinyNode107_14_339 room) (by decide)), True.intro⟩

theorem tinyNode107_14_826 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_827 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

#print axioms tinyNode107_14_827
end OMA.S_oeis_a225551.SolUpper107
