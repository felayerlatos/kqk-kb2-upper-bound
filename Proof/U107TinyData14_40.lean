import U107TinyData14_22
import U107TinyData14_24
import U107TinyData14_28
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_31
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_36
import U91Base
import U93Rows1600
import U93Rows1601

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1840 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,11)) (tr a (-3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1408 room) (by decide)), tinyNode107_14_1656 room, tinyNode107_14_1657 room, True.intro⟩

theorem tinyNode107_14_1841 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,11)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1409 room) (by decide)), (liftBudget (tinyNode107_14_1410 room) (by decide)), tinyNode107_14_1657 room, (liftBudget (tinyNode107_14_1411 room) (by decide)), tinyNode107_14_1658 room, tinyNode107_14_1659 room, True.intro⟩

theorem tinyNode107_14_1842 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,11)) (tr a (1,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,6))
    (children:=[(-2,2),(-2,4),(-1,2),(0,2),(0,3),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1028 room) (by decide)), tinyNode107_14_1627 room, (liftBudget (tinyNode107_14_1029 room) (by decide)), (liftBudget (tinyNode107_14_1030 room) (by decide)), (liftBudget (tinyNode107_14_1367 room) (by decide)), (liftBudget (tinyNode107_14_1368 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1843 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,11)) (tr a (1,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-3,10)) (t:=(1,6))
    (children:=[(-2,4),(-2,5),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1601 room, tinyNode107_14_1602 room, (liftBudget (tinyNode107_14_1321 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1844 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-2,11)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1032 room) (by decide)), (liftBudget (tinyNode107_14_1370 room) (by decide)), tinyNode107_14_1633 room, (liftBudget (tinyNode107_14_1371 room) (by decide)), tinyNode107_14_1634 room, True.intro⟩

theorem tinyNode107_14_1845 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,9)) (tr a (1,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2970 g))

theorem tinyNode107_14_1846 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,9)) (tr a (2,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(-3,5))
    (children:=[(-1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1641 room, True.intro⟩

theorem tinyNode107_14_1847 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,9)) (tr a (2,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-10,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_501 g))

theorem tinyNode107_14_1848 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-3) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5108 g))

theorem tinyNode107_14_1849 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-3) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5109 g))

theorem tinyNode107_14_1850 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3157 g))

theorem tinyNode107_14_1851 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3158 g))

theorem tinyNode107_14_1852 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5070 g))

theorem tinyNode107_14_1853 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5071 g))

theorem tinyNode107_14_1854 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-5,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5072 g))

theorem tinyNode107_14_1855 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,4)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-1,5),(0,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1410 room) (by decide)), tinyNode107_14_1656 room, tinyNode107_14_1658 room, tinyNode107_14_1659 room, True.intro⟩

theorem tinyNode107_14_1856 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,6)) (tr a (2,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(4,6))
    (children:=[(1,4),(1,5),(2,3),(2,5),(3,3),(3,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1688 room, tinyNode107_14_1689 room, (liftBudget (tinyNode107_14_1440 room) (by decide)), (liftBudget (tinyNode107_14_1441 room) (by decide)), (liftBudget (tinyNode107_14_1442 room) (by decide)), (liftBudget (tinyNode107_14_1443 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1857 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,6)) (tr a (2,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(4,6))
    (children:=[(1,4),(1,5),(3,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1688 room, tinyNode107_14_1689 room, (liftBudget (tinyNode107_14_1443 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1858 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5190 g))

theorem tinyNode107_14_1859 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5191 g))

theorem tinyNode107_14_1860 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (0,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(0,10))
    (children:=[(-2,6),(-2,7),(-1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1604 room, tinyNode107_14_1605 room, (liftBudget (tinyNode107_14_1329 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1861 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,7)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(1,6))
    (children:=[(-3,4),(-3,5),(-2,4),(-1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1662 room, tinyNode107_14_1663 room, tinyNode107_14_1664 room, (liftBudget (tinyNode107_14_1425 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1862 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,7)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-4,7))
    (children:=[(-3,5),(-1,5),(-1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1653 room, tinyNode107_14_1654 room, tinyNode107_14_1655 room, True.intro⟩

theorem tinyNode107_14_1863 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5190 g))

theorem tinyNode107_14_1864 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5191 g))

theorem tinyNode107_14_1865 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(1,9))
    (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1136 room) (by decide)), (liftBudget (tinyNode107_14_1460 room) (by decide)), tinyNode107_14_1697 room, (liftBudget (tinyNode107_14_1137 room) (by decide)), tinyNode107_14_1699 room, True.intro⟩

theorem tinyNode107_14_1866 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(1,7))
    (children:=[(-1,4),(-1,6),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1665 room, tinyNode107_14_1666 room, tinyNode107_14_1667 room, True.intro⟩

theorem tinyNode107_14_1867 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(1,9))
    (children:=[(-1,5),(-1,6),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1697 room, tinyNode107_14_1698 room, tinyNode107_14_1699 room, tinyNode107_14_1700 room, True.intro⟩

theorem tinyNode107_14_1868 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9))
    (children:=[(-1,6),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1607 room, (liftBudget (tinyNode107_14_1341 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1869 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1408 room) (by decide)), tinyNode107_14_1656 room, tinyNode107_14_1657 room, True.intro⟩

theorem tinyNode107_14_1870 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1409 room) (by decide)), (liftBudget (tinyNode107_14_1410 room) (by decide)), tinyNode107_14_1657 room, (liftBudget (tinyNode107_14_1411 room) (by decide)), tinyNode107_14_1658 room, tinyNode107_14_1659 room, True.intro⟩

theorem tinyNode107_14_1871 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-1,5),(0,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1410 room) (by decide)), tinyNode107_14_1656 room, tinyNode107_14_1658 room, tinyNode107_14_1659 room, True.intro⟩

theorem tinyNode107_14_1872 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4217 g))

theorem tinyNode107_14_1873 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,7)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-9,11,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6028 g))

theorem tinyNode107_14_1874 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,7)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6029 g))

theorem tinyNode107_14_1875 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2837 g))

theorem tinyNode107_14_1876 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5136 g))

theorem tinyNode107_14_1877 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2842 g))

theorem tinyNode107_14_1878 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1673 room, tinyNode107_14_1674 room, (liftBudget (tinyNode107_14_1430 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1879 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,7))
    (children:=[(-1,5),(-1,6),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1675 room, tinyNode107_14_1676 room, tinyNode107_14_1678 room, True.intro⟩

theorem tinyNode107_14_1880 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(2,10))
    (children:=[(-2,4),(-2,5),(-1,4),(-1,6),(0,4),(0,5),(0,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1349 room) (by decide)), tinyNode107_14_1617 room, (liftBudget (tinyNode107_14_1350 room) (by decide)), (liftBudget (tinyNode107_14_1351 room) (by decide)), (liftBudget (tinyNode107_14_1352 room) (by decide)), tinyNode107_14_1619 room, tinyNode107_14_1620 room, True.intro⟩

theorem tinyNode107_14_1881 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1673 room, tinyNode107_14_1674 room, (liftBudget (tinyNode107_14_1430 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1882 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2973 g))

theorem tinyNode107_14_1883 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5070 g))

theorem tinyNode107_14_1884 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5071 g))

theorem tinyNode107_14_1885 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3157 g))

#print axioms tinyNode107_14_1885
end OMA.S_oeis_a225551.SolUpper107
