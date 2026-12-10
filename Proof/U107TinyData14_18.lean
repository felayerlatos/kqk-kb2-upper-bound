import U107TinyData14_02
import U107TinyData14_03
import U107TinyData14_04
import U107TinyData14_05
import U107TinyData14_06
import U107TinyData14_07
import U107TinyData14_09
import U107TinyData14_10
import U107TinyData14_11
import U107TinyData14_12
import U91Base
import U93Rows1201
import U93Rows1202
import U96Foot1200
import U96Foot1201

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_828 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_829 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_830 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-5,2))
    (children:=[(-3,1),(-2,0),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_548 room, (liftBudget (tinyNode107_14_325 room) (by decide)), (liftBudget (tinyNode107_14_326 room) (by decide)), tinyNode107_14_550 room, True.intro⟩

theorem tinyNode107_14_831 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (-3,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-3,2))
    (children:=[(-2,0),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_329 room) (by decide)), (liftBudget (tinyNode107_14_330 room) (by decide)), tinyNode107_14_554 room, True.intro⟩

theorem tinyNode107_14_832 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5048 g))

theorem tinyNode107_14_833 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5049 g))

theorem tinyNode107_14_834 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(1,3))
    (children:=[(-2,1),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_534 room, (liftBudget (tinyNode107_14_160 room) (by decide)), tinyNode107_14_536 room, True.intro⟩

theorem tinyNode107_14_835 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_459 room, tinyNode107_14_460 room, tinyNode107_14_461 room, True.intro⟩

theorem tinyNode107_14_836 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_122 room) (by decide)), tinyNode107_14_461 room, True.intro⟩

theorem tinyNode107_14_837 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5038 g))

theorem tinyNode107_14_838 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(2,3))
    (children:=[(-3,0),(-3,1),(-2,1),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_255 room) (by decide)), tinyNode107_14_462 room, tinyNode107_14_464 room, tinyNode107_14_466 room, True.intro⟩

theorem tinyNode107_14_839 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5391 g))

theorem tinyNode107_14_840 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5392 g))

theorem tinyNode107_14_841 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5114 g))

theorem tinyNode107_14_842 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5115 g))

theorem tinyNode107_14_843 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(1,9)) (t:=(2,3))
    (children:=[(-1,1),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_593 room, (liftBudget (tinyNode107_14_187 room) (by decide)), tinyNode107_14_594 room, True.intro⟩

theorem tinyNode107_14_844 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5387 g))

theorem tinyNode107_14_845 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5119 g))

theorem tinyNode107_14_846 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_556 room, tinyNode107_14_557 room, (liftBudget (tinyNode107_14_332 room) (by decide)), True.intro⟩

theorem tinyNode107_14_847 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,2)) (tr a (-3,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-4,2))
    (children:=[(-2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_551 room, True.intro⟩

theorem tinyNode107_14_848 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,2)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-5,2))
    (children:=[(-4,0),(-2,0),(-2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_324 room) (by decide)), (liftBudget (tinyNode107_14_325 room) (by decide)), tinyNode107_14_549 room, True.intro⟩

theorem tinyNode107_14_849 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,2)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-3,2))
    (children:=[(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_553 room, True.intro⟩

theorem tinyNode107_14_850 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,2)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-4,2))
    (children:=[(-3,0),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_327 room) (by decide)), (liftBudget (tinyNode107_14_328 room) (by decide)), tinyNode107_14_552 room, True.intro⟩

theorem tinyNode107_14_851 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_852 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_853 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

theorem tinyNode107_14_854 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5377 g))

theorem tinyNode107_14_855 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_334 room) (by decide)), tinyNode107_14_560 room, (liftBudget (tinyNode107_14_335 room) (by decide)), True.intro⟩

theorem tinyNode107_14_856 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,4)) (tr a (2,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(5,2))
    (children:=[(1,0),(1,1),(2,0),(3,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_340 room) (by decide)), tinyNode107_14_565 room, (liftBudget (tinyNode107_14_341 room) (by decide)), tinyNode107_14_566 room, True.intro⟩

theorem tinyNode107_14_857 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_558 room, tinyNode107_14_559 room, (liftBudget (tinyNode107_14_334 room) (by decide)), tinyNode107_14_561 room, True.intro⟩

theorem tinyNode107_14_858 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,11)) (tr a (1,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,11)) (t:=(1,1))
    (children:=[(-2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_567 room, True.intro⟩

theorem tinyNode107_14_859 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,11)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5368 g))

theorem tinyNode107_14_860 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,11)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-8,10,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5369 g))

theorem tinyNode107_14_861 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,1),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_274 room) (by decide)), tinyNode107_14_480 room, tinyNode107_14_481 room, tinyNode107_14_482 room, True.intro⟩

theorem tinyNode107_14_862 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,11)) (tr a (3,2)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_275 room) (by decide)), tinyNode107_14_481 room, (liftBudget (tinyNode107_14_276 room) (by decide)), True.intro⟩

theorem tinyNode107_14_863 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (0,11)) (tr a (3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(0,11)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_570 room, (liftBudget (tinyNode107_14_344 room) (by decide)), True.intro⟩

theorem tinyNode107_14_864 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,7)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-7,4,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1578 g))

theorem tinyNode107_14_865 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,7)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_911 g))

theorem tinyNode107_14_866 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,7)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-8,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_912 g))

theorem tinyNode107_14_867 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2821 g))

theorem tinyNode107_14_868 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (2,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2822 g))

theorem tinyNode107_14_869 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1042 g))

theorem tinyNode107_14_870 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(1,8)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_573 room, tinyNode107_14_574 room, (liftBudget (tinyNode107_14_352 room) (by decide)), True.intro⟩

theorem tinyNode107_14_871 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2802 g))

theorem tinyNode107_14_872 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2803 g))

theorem tinyNode107_14_873 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (1,8)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(1,8)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_577 room, tinyNode107_14_578 room, tinyNode107_14_579 room, (liftBudget (tinyNode107_14_358 room) (by decide)), True.intro⟩

#print axioms tinyNode107_14_873
end OMA.S_oeis_a225551.SolUpper107
