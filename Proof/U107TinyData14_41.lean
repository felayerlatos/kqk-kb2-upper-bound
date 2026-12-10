import U107TinyData14_22
import U107TinyData14_24
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_35
import U107TinyData14_36
import U107TinyData14_37
import U91Base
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

theorem tinyNode107_14_1886 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3158 g))

theorem tinyNode107_14_1887 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5108 g))

theorem tinyNode107_14_1888 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,10)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(3,6))
    (children:=[(0,4),(0,5),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1681 room, tinyNode107_14_1682 room, (liftBudget (tinyNode107_14_1439 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1889 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,10)) (tr a (1,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(3,7))
    (children:=[(0,5),(0,6),(2,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1683 room, tinyNode107_14_1684 room, tinyNode107_14_1685 room, True.intro⟩

theorem tinyNode107_14_1890 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (-3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1408 room) (by decide)), tinyNode107_14_1656 room, tinyNode107_14_1657 room, True.intro⟩

theorem tinyNode107_14_1891 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1409 room) (by decide)), (liftBudget (tinyNode107_14_1410 room) (by decide)), tinyNode107_14_1657 room, (liftBudget (tinyNode107_14_1411 room) (by decide)), tinyNode107_14_1658 room, tinyNode107_14_1659 room, True.intro⟩

theorem tinyNode107_14_1892 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (-2,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-2,6))
    (children:=[(-1,3),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1419 room) (by decide)), (liftBudget (tinyNode107_14_1420 room) (by decide)), tinyNode107_14_1661 room, True.intro⟩

theorem tinyNode107_14_1893 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (-2,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,3),(0,5),(1,5),(2,3),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1474 room) (by decide)), (liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1711 room, (liftBudget (tinyNode107_14_1476 room) (by decide)), tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1894 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (-2,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1895 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1032 room) (by decide)), (liftBudget (tinyNode107_14_1370 room) (by decide)), tinyNode107_14_1633 room, (liftBudget (tinyNode107_14_1371 room) (by decide)), tinyNode107_14_1634 room, True.intro⟩

theorem tinyNode107_14_1896 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (-1,11)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,11)) (t:=(2,5))
    (children:=[(-1,3),(-1,4),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1691 room, tinyNode107_14_1692 room, tinyNode107_14_1693 room, True.intro⟩

theorem tinyNode107_14_1897 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,9)) (tr a (2,8)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1659 g))

theorem tinyNode107_14_1898 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (-2,4)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1473 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1711 room, True.intro⟩

theorem tinyNode107_14_1899 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (-2,4)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1900 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (-2,5)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-2,5))
    (children:=[(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1695 room, True.intro⟩

theorem tinyNode107_14_1901 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (-2,11)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-9,9,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5002 g))

theorem tinyNode107_14_1902 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (-2,11)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4994 g))

theorem tinyNode107_14_1903 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (0,9)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1470 room) (by decide)), tinyNode107_14_1705 room, tinyNode107_14_1706 room, True.intro⟩

theorem tinyNode107_14_1904 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (0,9)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-10,11,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4827 g))

theorem tinyNode107_14_1905 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (0,9)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-7,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4829 g))

theorem tinyNode107_14_1906 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (0,9)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(3,6))
    (children:=[(0,4),(0,5),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1722 room, tinyNode107_14_1723 room, (liftBudget (tinyNode107_14_1488 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1907 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (0,9)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-10,11,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4827 g))

theorem tinyNode107_14_1908 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (0,9)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-7,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4829 g))

theorem tinyNode107_14_1909 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(1,9))
    (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1136 room) (by decide)), (liftBudget (tinyNode107_14_1460 room) (by decide)), tinyNode107_14_1697 room, (liftBudget (tinyNode107_14_1137 room) (by decide)), tinyNode107_14_1699 room, True.intro⟩

theorem tinyNode107_14_1910 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1473 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1711 room, True.intro⟩

theorem tinyNode107_14_1911 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(1,9))
    (children:=[(-1,5),(-1,6),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1697 room, tinyNode107_14_1698 room, tinyNode107_14_1699 room, tinyNode107_14_1700 room, True.intro⟩

theorem tinyNode107_14_1912 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,9))
    (children:=[(-1,6),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1643 room, (liftBudget (tinyNode107_14_1383 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1913 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,10))
    (children:=[(-1,6),(-1,7),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1644 room, tinyNode107_14_1645 room, (liftBudget (tinyNode107_14_1385 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1914 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,7)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(2,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1715 room, tinyNode107_14_1716 room, tinyNode107_14_1717 room, (liftBudget (tinyNode107_14_1481 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1915 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,7)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-3,7))
    (children:=[(-2,5),(0,5),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1707 room, tinyNode107_14_1708 room, tinyNode107_14_1709 room, True.intro⟩

theorem tinyNode107_14_1916 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5190 g))

theorem tinyNode107_14_1917 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5191 g))

theorem tinyNode107_14_1918 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1717 room, tinyNode107_14_1718 room, (liftBudget (tinyNode107_14_1482 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1919 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(2,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1715 room, tinyNode107_14_1716 room, tinyNode107_14_1717 room, (liftBudget (tinyNode107_14_1481 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1920 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1473 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1711 room, True.intro⟩

theorem tinyNode107_14_1921 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,10)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1922 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4217 g))

theorem tinyNode107_14_1923 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-9,11,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6028 g))

theorem tinyNode107_14_1924 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6029 g))

theorem tinyNode107_14_1925 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (-3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1408 room) (by decide)), tinyNode107_14_1656 room, tinyNode107_14_1657 room, True.intro⟩

theorem tinyNode107_14_1926 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1409 room) (by decide)), (liftBudget (tinyNode107_14_1410 room) (by decide)), tinyNode107_14_1657 room, (liftBudget (tinyNode107_14_1411 room) (by decide)), tinyNode107_14_1658 room, tinyNode107_14_1659 room, True.intro⟩

theorem tinyNode107_14_1927 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (-2,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-2,6))
    (children:=[(-1,3),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1419 room) (by decide)), (liftBudget (tinyNode107_14_1420 room) (by decide)), tinyNode107_14_1661 room, True.intro⟩

theorem tinyNode107_14_1928 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (-2,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,3),(0,5),(1,5),(2,3),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1474 room) (by decide)), (liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1711 room, (liftBudget (tinyNode107_14_1476 room) (by decide)), tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1929 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (-2,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1930 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(0,11)) (t:=(-4,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1490 room) (by decide)), (liftBudget (tinyNode107_14_1491 room) (by decide)), tinyNode107_14_1728 room, tinyNode107_14_1729 room, tinyNode107_14_1730 room, True.intro⟩

theorem tinyNode107_14_1931 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,11)) (t:=(2,5))
    (children:=[(-1,3),(-1,4),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1737 room, tinyNode107_14_1738 room, tinyNode107_14_1739 room, True.intro⟩

#print axioms tinyNode107_14_1931
end OMA.S_oeis_a225551.SolUpper107
