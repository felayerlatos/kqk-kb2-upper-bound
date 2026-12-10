import U107TinyData14_27
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_36
import U107TinyData14_37
import U107TinyData14_38
import U107TinyData14_39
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

theorem tinyNode107_14_1932 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1538 room) (by decide)), tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1772 room, (liftBudget (tinyNode107_14_1539 room) (by decide)), (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1933 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(3,6))
    (children:=[(0,4),(0,5),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1681 room, tinyNode107_14_1682 room, (liftBudget (tinyNode107_14_1439 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1934 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=15) (u:=(0,11)) (t:=(3,4))
    (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1740 room, tinyNode107_14_1741 room, tinyNode107_14_1742 room, (liftBudget (tinyNode107_14_1505 room) (by decide)), (liftBudget (tinyNode107_14_1506 room) (by decide)), (liftBudget (tinyNode107_14_1507 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1935 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(0,11)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1492 room) (by decide)), (liftBudget (tinyNode107_14_1493 room) (by decide)), tinyNode107_14_1731 room, tinyNode107_14_1732 room, True.intro⟩

theorem tinyNode107_14_1936 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (0,11)) (tr a (3,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,11)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1733 room, tinyNode107_14_1734 room, tinyNode107_14_1735 room, True.intro⟩

theorem tinyNode107_14_1937 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (-3,10)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4771 g))

theorem tinyNode107_14_1938 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (-3,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-10,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_274 g))

theorem tinyNode107_14_1939 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (-3,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2233 g))

theorem tinyNode107_14_1940 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(-1,5))
    (children:=[(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1751 room, True.intro⟩

theorem tinyNode107_14_1941 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(-4,8))
    (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1743 room, tinyNode107_14_1744 room, (liftBudget (tinyNode107_14_1512 room) (by decide)), tinyNode107_14_1746 room, tinyNode107_14_1747 room, tinyNode107_14_1748 room, tinyNode107_14_1749 room, True.intro⟩

theorem tinyNode107_14_1942 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(-4,8))
    (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1743 room, tinyNode107_14_1744 room, tinyNode107_14_1745 room, tinyNode107_14_1748 room, tinyNode107_14_1749 room, True.intro⟩

theorem tinyNode107_14_1943 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,9)) (tr a (3,10)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(0,7))
    (children:=[(-3,5),(-3,6),(-1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1752 room, tinyNode107_14_1753 room, tinyNode107_14_1754 room, True.intro⟩

theorem tinyNode107_14_1944 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-4,9)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-4,6))
    (children:=[(-2,5),(-1,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1522 room) (by decide)), tinyNode107_14_1757 room, tinyNode107_14_1759 room, tinyNode107_14_1760 room, True.intro⟩

theorem tinyNode107_14_1945 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-4,9)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6034 g))

theorem tinyNode107_14_1946 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-4,9)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-1,6))
    (children:=[(0,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1527 room) (by decide)), tinyNode107_14_1765 room, tinyNode107_14_1766 room, True.intro⟩

theorem tinyNode107_14_1947 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-2,5)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-2,5))
    (children:=[(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1695 room, True.intro⟩

theorem tinyNode107_14_1948 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-2,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2842 g))

theorem tinyNode107_14_1949 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-2,8)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2837 g))

theorem tinyNode107_14_1950 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (-2,9)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4845 g))

theorem tinyNode107_14_1951 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (0,10)) (tr a (1,7)) := by
  apply checkedMove91 (k:=15) (u:=(2,9)) (t:=(0,10))
    (children:=[(1,6),(2,6),(2,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1565 room) (by decide)), tinyNode107_14_1792 room, tinyNode107_14_1793 room, True.intro⟩

theorem tinyNode107_14_1952 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (2,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(2,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1715 room, tinyNode107_14_1716 room, tinyNode107_14_1717 room, (liftBudget (tinyNode107_14_1481 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1953 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,6)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-4,6))
    (children:=[(-3,3),(-3,4),(-2,3),(-2,5),(-1,4),(-1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1519 room) (by decide)), (liftBudget (tinyNode107_14_1520 room) (by decide)), (liftBudget (tinyNode107_14_1521 room) (by decide)), (liftBudget (tinyNode107_14_1522 room) (by decide)), tinyNode107_14_1757 room, tinyNode107_14_1758 room, True.intro⟩

theorem tinyNode107_14_1954 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,6)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-4,6))
    (children:=[(-3,4),(-1,4),(-1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1520 room) (by decide)), tinyNode107_14_1757 room, tinyNode107_14_1758 room, True.intro⟩

theorem tinyNode107_14_1955 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1771 room, (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1956 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-2,7))
    (children:=[(-1,5),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1762 room, tinyNode107_14_1763 room, tinyNode107_14_1764 room, True.intro⟩

theorem tinyNode107_14_1957 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1538 room) (by decide)), tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1772 room, (liftBudget (tinyNode107_14_1539 room) (by decide)), (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1958 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1771 room, (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1959 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1771 room, (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1960 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,10)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-1,6))
    (children:=[(0,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1527 room) (by decide)), tinyNode107_14_1765 room, tinyNode107_14_1766 room, True.intro⟩

theorem tinyNode107_14_1961 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,10)) (tr a (3,11)) (tr a (2,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=2) (m:=false) (c:=⟨-9,9,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5002 g))

theorem tinyNode107_14_1962 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (-2,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(-2,6))
    (children:=[(-1,3),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1525 room) (by decide)), (liftBudget (tinyNode107_14_1526 room) (by decide)), tinyNode107_14_1761 room, True.intro⟩

theorem tinyNode107_14_1963 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (-2,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,3),(0,5),(1,5),(2,3),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1474 room) (by decide)), (liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1711 room, (liftBudget (tinyNode107_14_1476 room) (by decide)), tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1964 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (-2,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1475 room) (by decide)), tinyNode107_14_1710 room, tinyNode107_14_1712 room, tinyNode107_14_1713 room, True.intro⟩

theorem tinyNode107_14_1965 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,11)) (t:=(2,5))
    (children:=[(-1,3),(-1,4),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1779 room, tinyNode107_14_1780 room, tinyNode107_14_1781 room, True.intro⟩

theorem tinyNode107_14_1966 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1538 room) (by decide)), tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1772 room, (liftBudget (tinyNode107_14_1539 room) (by decide)), (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1967 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(3,6))
    (children:=[(0,4),(0,5),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1722 room, tinyNode107_14_1723 room, (liftBudget (tinyNode107_14_1488 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1968 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=15) (u:=(1,11)) (t:=(3,4))
    (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1783 room, tinyNode107_14_1784 room, tinyNode107_14_1785 room, (liftBudget (tinyNode107_14_1555 room) (by decide)), (liftBudget (tinyNode107_14_1262 room) (by decide)), (liftBudget (tinyNode107_14_1556 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1969 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(1,11)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1544 room) (by decide)), (liftBudget (tinyNode107_14_1545 room) (by decide)), tinyNode107_14_1774 room, tinyNode107_14_1775 room, True.intro⟩

theorem tinyNode107_14_1970 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (1,11)) (tr a (3,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,11)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1776 room, tinyNode107_14_1777 room, tinyNode107_14_1778 room, True.intro⟩

theorem tinyNode107_14_1971 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (-2,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4771 g))

theorem tinyNode107_14_1972 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (-2,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-10,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_274 g))

theorem tinyNode107_14_1973 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (-2,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2233 g))

theorem tinyNode107_14_1974 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (0,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=true) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2970 g))

theorem tinyNode107_14_1975 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (1,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=15) (u:=(2,9)) (t:=(1,7))
    (children:=[(-2,5),(-2,6),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1794 room, tinyNode107_14_1795 room, tinyNode107_14_1796 room, True.intro⟩

theorem tinyNode107_14_1976 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(2,9)) (t:=(-3,8))
    (children:=[(-1,7),(0,6),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1786 room, tinyNode107_14_1787 room, tinyNode107_14_1789 room, tinyNode107_14_1790 room, True.intro⟩

theorem tinyNode107_14_1977 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(2,9)) (t:=(-3,8))
    (children:=[(-1,5),(-1,7),(0,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1560 room) (by decide)), tinyNode107_14_1786 room, tinyNode107_14_1788 room, (liftBudget (tinyNode107_14_1561 room) (by decide)), tinyNode107_14_1789 room, tinyNode107_14_1790 room, True.intro⟩

#print axioms tinyNode107_14_1977
end OMA.S_oeis_a225551.SolUpper107
