import U107TinyData14_21
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_28
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_31
import U91Base
import U93Rows1500
import U93Rows1501
import U93Rows1502

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1656 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5064 g))

theorem tinyNode107_14_1657 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5065 g))

theorem tinyNode107_14_1658 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6024 g))

theorem tinyNode107_14_1659 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6027 g))

theorem tinyNode107_14_1660 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,8)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5192 g))

theorem tinyNode107_14_1661 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1325 room, tinyNode107_14_1326 room, tinyNode107_14_1327 room, True.intro⟩

theorem tinyNode107_14_1662 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-3) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6024 g))

theorem tinyNode107_14_1663 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-3) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6027 g))

theorem tinyNode107_14_1664 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5064 g))

theorem tinyNode107_14_1665 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,7)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(1,5))
    (children:=[(-2,3),(-2,4),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1421 room, tinyNode107_14_1422 room, (liftBudget (tinyNode107_14_1089 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1666 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,7)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,7))
    (children:=[(-2,5),(-2,6),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1332 room, tinyNode107_14_1333 room, tinyNode107_14_1336 room, True.intro⟩

theorem tinyNode107_14_1667 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1434 room, tinyNode107_14_1435 room, tinyNode107_14_1436 room, tinyNode107_14_1438 room, True.intro⟩

theorem tinyNode107_14_1668 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,7))
    (children:=[(-1,4),(-1,6),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1334 room, tinyNode107_14_1335 room, (liftBudget (tinyNode107_14_1007 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1669 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5192 g))

theorem tinyNode107_14_1670 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(1,5))
    (children:=[(-1,2),(-1,4),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1087 room) (by decide)), tinyNode107_14_1423 room, (liftBudget (tinyNode107_14_1088 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1671 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,10)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(1,5))
    (children:=[(-2,3),(-2,4),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1421 room, tinyNode107_14_1422 room, (liftBudget (tinyNode107_14_1089 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1672 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(1,5))
    (children:=[(-1,2),(-1,4),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1087 room) (by decide)), tinyNode107_14_1423 room, (liftBudget (tinyNode107_14_1088 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1673 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5133 g))

theorem tinyNode107_14_1674 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5134 g))

theorem tinyNode107_14_1675 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3151 g))

theorem tinyNode107_14_1676 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3152 g))

theorem tinyNode107_14_1677 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_6030 g))

theorem tinyNode107_14_1678 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3156 g))

theorem tinyNode107_14_1679 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5140 g))

theorem tinyNode107_14_1680 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1075 room) (by decide)), tinyNode107_14_1414 room, tinyNode107_14_1415 room, True.intro⟩

theorem tinyNode107_14_1681 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5100 g))

theorem tinyNode107_14_1682 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5101 g))

theorem tinyNode107_14_1683 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3086 g))

theorem tinyNode107_14_1684 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3087 g))

theorem tinyNode107_14_1685 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,7)) (tr a (2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3110 g))

theorem tinyNode107_14_1686 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1434 room, tinyNode107_14_1435 room, tinyNode107_14_1436 room, tinyNode107_14_1438 room, True.intro⟩

theorem tinyNode107_14_1687 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,8)) (tr a (1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,5))
    (children:=[(0,3),(0,4),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1436 room, tinyNode107_14_1437 room, (liftBudget (tinyNode107_14_1108 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1688 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (4,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5162 g))

theorem tinyNode107_14_1689 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (4,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5168 g))

theorem tinyNode107_14_1690 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,11)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=14) (u:=(-1,11)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1116 room) (by decide)), tinyNode107_14_1444 room, tinyNode107_14_1445 room, True.intro⟩

theorem tinyNode107_14_1691 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,11)) (tr a (2,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(2,5))
    (children:=[(-2,2),(-2,3),(-2,4),(-1,4),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1037 room) (by decide)), tinyNode107_14_1372 room, tinyNode107_14_1373 room, tinyNode107_14_1375 room, (liftBudget (tinyNode107_14_1038 room) (by decide)), tinyNode107_14_1376 room, True.intro⟩

theorem tinyNode107_14_1692 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,11)) (tr a (2,5)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(2,5))
    (children:=[(-2,3),(-2,4),(-1,3),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1372 room, tinyNode107_14_1373 room, tinyNode107_14_1374 room, tinyNode107_14_1376 room, True.intro⟩

theorem tinyNode107_14_1693 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,11)) (tr a (2,5)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,11)) (t:=(3,4))
    (children:=[(0,2),(0,3),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1451 room, tinyNode107_14_1452 room, tinyNode107_14_1453 room, True.intro⟩

theorem tinyNode107_14_1694 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,11)) (tr a (2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,11)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1447 room, tinyNode107_14_1448 room, tinyNode107_14_1449 room, True.intro⟩

theorem tinyNode107_14_1695 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (-2,5)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2969 g))

theorem tinyNode107_14_1696 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1463 room, tinyNode107_14_1464 room, (liftBudget (tinyNode107_14_1150 room) (by decide)), (liftBudget (tinyNode107_14_1151 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1697 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,9)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4825 g))

theorem tinyNode107_14_1698 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,9)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_4826 g))

theorem tinyNode107_14_1699 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,9)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4795 g))

theorem tinyNode107_14_1700 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,9)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-9,9,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_4796 g))

theorem tinyNode107_14_1701 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1461 room, tinyNode107_14_1462 room, (liftBudget (tinyNode107_14_1145 room) (by decide)), True.intro⟩

#print axioms tinyNode107_14_1701
end OMA.S_oeis_a225551.SolUpper107
