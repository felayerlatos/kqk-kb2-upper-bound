import U107TinyData14_02
import U107TinyData14_04
import U107TinyData14_08
import U107TinyData14_09
import U91Base
import U92Plan02
import U93Rows1103
import U93Rows1104
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1203
import U96Foot1201

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_644 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,10)) (tr a (3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(2,10)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_405 room, (liftBudget (tinyNode107_14_208 room) (by decide)), True.intro⟩

theorem tinyNode107_14_645 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (2,11)) (tr a (3,1)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=10) (u:=(2,11)) (t:=(-3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_407 room, True.intro⟩

theorem tinyNode107_14_646 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (3,9)) (tr a (2,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-10,3,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6004 g))

theorem tinyNode107_14_647 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (3,9)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-10,3,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5058 g))

theorem tinyNode107_14_648 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (3,9)) (tr a (2,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-8,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_6000 g))

theorem tinyNode107_14_649 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,9)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3084 g))

theorem tinyNode107_14_650 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5591 g))

theorem tinyNode107_14_651 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5592 g))

theorem tinyNode107_14_652 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5103 g))

theorem tinyNode107_14_653 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3189 g))

theorem tinyNode107_14_654 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3192 g))

theorem tinyNode107_14_655 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,10)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5147 g))

theorem tinyNode107_14_656 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,10)) (tr a (1,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3359 g))

theorem tinyNode107_14_657 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-3,10)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-11,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5154 g))

theorem tinyNode107_14_658 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-4,1)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-8,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1314 g))

theorem tinyNode107_14_659 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,7)) (tr a (2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-7,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat92_217 g))

theorem tinyNode107_14_660 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,7)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3108 g))

theorem tinyNode107_14_661 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-10,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1668 g))

theorem tinyNode107_14_662 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-7,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3040 g))

theorem tinyNode107_14_663 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-8,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_988 g))

theorem tinyNode107_14_664 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2998 g))

theorem tinyNode107_14_665 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-7,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2995 g))

theorem tinyNode107_14_666 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3016 g))

theorem tinyNode107_14_667 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3017 g))

theorem tinyNode107_14_668 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=true) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4682 g))

theorem tinyNode107_14_669 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3065 g))

theorem tinyNode107_14_670 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3075 g))

theorem tinyNode107_14_671 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3103 g))

theorem tinyNode107_14_672 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_107 room) (by decide)), tinyNode107_14_425 room, True.intro⟩

theorem tinyNode107_14_673 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-4,3))
    (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_418 room, tinyNode107_14_419 room, (liftBudget (tinyNode107_14_219 room) (by decide)), tinyNode107_14_421 room, tinyNode107_14_422 room, tinyNode107_14_423 room, tinyNode107_14_424 room, True.intro⟩

theorem tinyNode107_14_674 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-4,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_418 room, tinyNode107_14_419 room, tinyNode107_14_420 room, tinyNode107_14_423 room, tinyNode107_14_424 room, True.intro⟩

theorem tinyNode107_14_675 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3084 g))

theorem tinyNode107_14_676 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5591 g))

theorem tinyNode107_14_677 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5592 g))

theorem tinyNode107_14_678 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5103 g))

theorem tinyNode107_14_679 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3189 g))

theorem tinyNode107_14_680 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3192 g))

theorem tinyNode107_14_681 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-7,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5123 g))

theorem tinyNode107_14_682 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-9,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5126 g))

theorem tinyNode107_14_683 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5127 g))

theorem tinyNode107_14_684 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (0,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5114 g))

theorem tinyNode107_14_685 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (0,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5115 g))

theorem tinyNode107_14_686 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (0,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5119 g))

theorem tinyNode107_14_687 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5375 g))

theorem tinyNode107_14_688 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-3) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5376 g))

theorem tinyNode107_14_689 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-2) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5078 g))

#print axioms tinyNode107_14_689
end OMA.S_oeis_a225551.SolUpper107
