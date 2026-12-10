import U107TinyData14_07
import U107TinyData14_12
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_26
import U107TinyData14_27
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_33
import U107TinyData14_34
import U91Base
import U93Rows1500
import U93Rows1501
import U93Rows1502
import U96Foot1500

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1748 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3031 g))

theorem tinyNode107_14_1749 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-9,9,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3032 g))

theorem tinyNode107_14_1750 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-3,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4681 g))

theorem tinyNode107_14_1751 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-1,5)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2969 g))

theorem tinyNode107_14_1752 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-3) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4769 g))

theorem tinyNode107_14_1753 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-3) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4770 g))

theorem tinyNode107_14_1754 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4743 g))

theorem tinyNode107_14_1755 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(1,9)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1513 room, tinyNode107_14_1514 room, (liftBudget (tinyNode107_14_1209 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1756 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (3,8)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-10,10,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1601 g))

theorem tinyNode107_14_1757 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-4,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5162 g))

theorem tinyNode107_14_1758 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-4,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5168 g))

theorem tinyNode107_14_1759 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-4,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5454 g))

theorem tinyNode107_14_1760 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-4,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5476 g))

theorem tinyNode107_14_1761 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1134 room) (by decide)), tinyNode107_14_1454 room, tinyNode107_14_1455 room, True.intro⟩

theorem tinyNode107_14_1762 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3156 g))

theorem tinyNode107_14_1763 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3151 g))

theorem tinyNode107_14_1764 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-2,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3152 g))

theorem tinyNode107_14_1765 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-1,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5064 g))

theorem tinyNode107_14_1766 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (-1,6)) (tr a (2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5065 g))

theorem tinyNode107_14_1767 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (2,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(-2,3),(-2,4),(-1,3),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1530 room, tinyNode107_14_1531 room, tinyNode107_14_1532 room, tinyNode107_14_1534 room, True.intro⟩

theorem tinyNode107_14_1768 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1228 room) (by decide)), tinyNode107_14_1523 room, tinyNode107_14_1524 room, True.intro⟩

theorem tinyNode107_14_1769 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (3,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6024 g))

theorem tinyNode107_14_1770 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6027 g))

theorem tinyNode107_14_1771 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5064 g))

theorem tinyNode107_14_1772 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5065 g))

theorem tinyNode107_14_1773 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,10)) (tr a (3,7)) (tr a (2,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(3,7))
    (children:=[(1,4),(1,6),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1465 room, tinyNode107_14_1466 room, (liftBudget (tinyNode107_14_1152 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1774 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (-3,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=14) (u:=(1,11)) (t:=(0,4))
    (children:=[(1,1),(2,1),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1547 room, tinyNode107_14_1548 room, tinyNode107_14_1549 room, True.intro⟩

theorem tinyNode107_14_1775 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (-3,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(-3,4))
    (children:=[(0,2),(0,3),(1,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1159 room) (by decide)), (liftBudget (tinyNode107_14_1160 room) (by decide)), (liftBudget (tinyNode107_14_1162 room) (by decide)), tinyNode107_14_1468 room, tinyNode107_14_1469 room, True.intro⟩

theorem tinyNode107_14_1776 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (-2,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,11)) (t:=(-3,4))
    (children:=[(-2,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1543 room, tinyNode107_14_1545 room, tinyNode107_14_1546 room, True.intro⟩

theorem tinyNode107_14_1777 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (-2,5)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(-2,5))
    (children:=[(0,2),(0,4),(1,4),(2,2),(2,3),(2,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1283 room) (by decide)), tinyNode107_14_1578 room, tinyNode107_14_1580 room, (liftBudget (tinyNode107_14_1284 room) (by decide)), tinyNode107_14_1581 room, tinyNode107_14_1582 room, True.intro⟩

theorem tinyNode107_14_1778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (-2,5)) (tr a (1,4)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(-2,5))
    (children:=[(0,4),(1,3),(2,3),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1578 room, tinyNode107_14_1579 room, tinyNode107_14_1581 room, tinyNode107_14_1582 room, True.intro⟩

theorem tinyNode107_14_1779 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (2,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(-2,2),(-2,3),(-2,4),(-1,4),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1529 room, tinyNode107_14_1530 room, tinyNode107_14_1531 room, tinyNode107_14_1533 room, (liftBudget (tinyNode107_14_1246 room) (by decide)), tinyNode107_14_1534 room, True.intro⟩

theorem tinyNode107_14_1780 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (2,5)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(-2,3),(-2,4),(-1,3),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1530 room, tinyNode107_14_1531 room, tinyNode107_14_1532 room, tinyNode107_14_1534 room, True.intro⟩

theorem tinyNode107_14_1781 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (2,5)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(0,2),(0,4),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1246 room) (by decide)), tinyNode107_14_1534 room, (liftBudget (tinyNode107_14_1247 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1782 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,11)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1550 room, tinyNode107_14_1551 room, tinyNode107_14_1552 room, True.intro⟩

theorem tinyNode107_14_1783 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (3,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(3,4))
    (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_562 room) (by decide)), (liftBudget (tinyNode107_14_1178 room) (by decide)), tinyNode107_14_1484 room, (liftBudget (tinyNode107_14_1180 room) (by decide)), (liftBudget (tinyNode107_14_336 room) (by decide)), (liftBudget (tinyNode107_14_1182 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1784 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (3,4)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(3,4))
    (children:=[(-2,1),(-2,2),(-2,3),(-1,1),(-1,3),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1178 room) (by decide)), tinyNode107_14_1484 room, tinyNode107_14_1485 room, (liftBudget (tinyNode107_14_1179 room) (by decide)), (liftBudget (tinyNode107_14_1181 room) (by decide)), (liftBudget (tinyNode107_14_1182 room) (by decide)), (liftBudget (tinyNode107_14_1183 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1785 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,11)) (tr a (3,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,11)) (t:=(-3,4))
    (children:=[(-2,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1543 room, tinyNode107_14_1545 room, tinyNode107_14_1546 room, True.intro⟩

theorem tinyNode107_14_1786 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (-3,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-9,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3179 g))

theorem tinyNode107_14_1787 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (-3,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1646 g))

theorem tinyNode107_14_1788 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (-3,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-10,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1648 g))

theorem tinyNode107_14_1789 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (-3,8)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3042 g))

theorem tinyNode107_14_1790 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (-3,8)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3034 g))

theorem tinyNode107_14_1791 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (-2,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4681 g))

theorem tinyNode107_14_1792 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (0,10)) (tr a (2,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2959 g))

theorem tinyNode107_14_1793 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (0,10)) (tr a (2,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=true) (c:=⟨-9,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2972 g))

#print axioms tinyNode107_14_1793
end OMA.S_oeis_a225551.SolUpper107
