import U107TinyData14_22
import U107TinyData14_26
import U107TinyData14_27
import U107TinyData14_29
import U107TinyData14_32
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_35
import U91Base
import U93Rows1500
import U93Rows1501
import U93Rows1600
import U93Rows1601
import U96Foot1600

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1794 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (1,7)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4769 g))

theorem tinyNode107_14_1795 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (1,7)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4770 g))

theorem tinyNode107_14_1796 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (1,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4743 g))

theorem tinyNode107_14_1797 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(2,9)) (t:=(-2,7))
    (children:=[(-1,5),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1562 room, tinyNode107_14_1563 room, tinyNode107_14_1564 room, True.intro⟩

theorem tinyNode107_14_1798 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(2,9)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1567 room, tinyNode107_14_1568 room, tinyNode107_14_1569 room, True.intro⟩

theorem tinyNode107_14_1799 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,9)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(2,9)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1270 room) (by decide)), tinyNode107_14_1571 room, (liftBudget (tinyNode107_14_1271 room) (by decide)), (liftBudget (tinyNode107_14_1272 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1800 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5162 g))

theorem tinyNode107_14_1801 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5168 g))

theorem tinyNode107_14_1802 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-3,8)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-12,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5177 g))

theorem tinyNode107_14_1803 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3110 g))

theorem tinyNode107_14_1804 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3086 g))

theorem tinyNode107_14_1805 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-2,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3087 g))

theorem tinyNode107_14_1806 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (-1,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5133 g))

theorem tinyNode107_14_1807 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1585 room, tinyNode107_14_1586 room, tinyNode107_14_1587 room, tinyNode107_14_1588 room, True.intro⟩

theorem tinyNode107_14_1808 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=14) (u:=(1,9)) (t:=(3,6))
    (children:=[(0,4),(0,5),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1516 room, tinyNode107_14_1517 room, (liftBudget (tinyNode107_14_1216 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1809 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,10)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1585 room, tinyNode107_14_1586 room, tinyNode107_14_1587 room, tinyNode107_14_1588 room, True.intro⟩

theorem tinyNode107_14_1810 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,11)) (tr a (-3,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=14) (u:=(2,11)) (t:=(0,4))
    (children:=[(1,1),(2,1),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1594 room, tinyNode107_14_1595 room, tinyNode107_14_1596 room, True.intro⟩

theorem tinyNode107_14_1811 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,11)) (tr a (-3,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(-3,4))
    (children:=[(0,2),(0,3),(1,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1275 room) (by decide)), (liftBudget (tinyNode107_14_1276 room) (by decide)), (liftBudget (tinyNode107_14_1277 room) (by decide)), tinyNode107_14_1572 room, tinyNode107_14_1573 room, True.intro⟩

theorem tinyNode107_14_1812 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,11)) (tr a (-2,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(-2,5))
    (children:=[(-1,2),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1282 room) (by decide)), (liftBudget (tinyNode107_14_1283 room) (by decide)), tinyNode107_14_1578 room, True.intro⟩

theorem tinyNode107_14_1813 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,11)) (tr a (-2,5)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(-2,5))
    (children:=[(0,2),(0,4),(1,4),(2,2),(2,3),(2,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1283 room) (by decide)), tinyNode107_14_1578 room, tinyNode107_14_1580 room, (liftBudget (tinyNode107_14_1284 room) (by decide)), tinyNode107_14_1581 room, tinyNode107_14_1582 room, True.intro⟩

theorem tinyNode107_14_1814 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,11)) (tr a (-2,5)) (tr a (1,4)) := by
  apply checkedMove91 (k:=14) (u:=(2,10)) (t:=(-2,5))
    (children:=[(0,4),(1,3),(2,3),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1578 room, tinyNode107_14_1579 room, tinyNode107_14_1581 room, tinyNode107_14_1582 room, True.intro⟩

theorem tinyNode107_14_1815 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (2,11)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(-1,6))
    (children:=[(0,2),(0,4),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1232 room) (by decide)), tinyNode107_14_1527 room, (liftBudget (tinyNode107_14_1233 room) (by decide)), tinyNode107_14_1528 room, True.intro⟩

theorem tinyNode107_14_1816 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2233 g))

theorem tinyNode107_14_1817 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4771 g))

theorem tinyNode107_14_1818 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2272 g))

theorem tinyNode107_14_1819 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-10,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_274 g))

theorem tinyNode107_14_1820 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (-4,10)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-3) (m:=true) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2970 g))

theorem tinyNode107_14_1821 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (0,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2970 g))

theorem tinyNode107_14_1822 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,9)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1414 g))

theorem tinyNode107_14_1823 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(3,8))
    (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1356 room) (by decide)), tinyNode107_14_1621 room, tinyNode107_14_1622 room, tinyNode107_14_1623 room, (liftBudget (tinyNode107_14_1357 room) (by decide)), tinyNode107_14_1624 room, True.intro⟩

theorem tinyNode107_14_1824 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-10,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_501 g))

theorem tinyNode107_14_1825 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (2,9)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_4839 g))

theorem tinyNode107_14_1826 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (2,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2233 g))

theorem tinyNode107_14_1827 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,9)) (tr a (2,10)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4771 g))

theorem tinyNode107_14_1828 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,1))
    (children:=[(-1,2),(-1,4),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1022 room) (by decide)), tinyNode107_14_1625 room, tinyNode107_14_1626 room, True.intro⟩

theorem tinyNode107_14_1829 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,9)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4845 g))

theorem tinyNode107_14_1830 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,6))
    (children:=[(-2,4),(-2,5),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1627 room, tinyNode107_14_1628 room, (liftBudget (tinyNode107_14_1368 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1831 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,7))
    (children:=[(-2,5),(-2,6),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1629 room, tinyNode107_14_1630 room, tinyNode107_14_1631 room, True.intro⟩

theorem tinyNode107_14_1832 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,1))
    (children:=[(-1,2),(-1,4),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1022 room) (by decide)), tinyNode107_14_1625 room, tinyNode107_14_1626 room, True.intro⟩

theorem tinyNode107_14_1833 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2973 g))

theorem tinyNode107_14_1834 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(2,8))
    (children:=[(-2,5),(-2,6),(-2,7),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1611 room, tinyNode107_14_1612 room, tinyNode107_14_1613 room, tinyNode107_14_1614 room, (liftBudget (tinyNode107_14_1348 room) (by decide)), tinyNode107_14_1615 room, True.intro⟩

theorem tinyNode107_14_1835 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3158 g))

theorem tinyNode107_14_1836 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5108 g))

theorem tinyNode107_14_1837 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5109 g))

theorem tinyNode107_14_1838 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3163 g))

theorem tinyNode107_14_1839 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(2,7))
    (children:=[(-1,5),(-1,6),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1635 room, tinyNode107_14_1636 room, tinyNode107_14_1637 room, True.intro⟩

#print axioms tinyNode107_14_1839
end OMA.S_oeis_a225551.SolUpper107
