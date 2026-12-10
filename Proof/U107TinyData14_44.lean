import U107TinyData14_23
import U107TinyData14_25
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_31
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_36
import U107TinyData14_37
import U107TinyData14_38
import U107TinyData14_39
import U107TinyData14_40
import U107TinyData14_41
import U107TinyData14_42
import U91Base
import U93Rows1700
import U93Rows1701

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_2024 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (1,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(1,7))
    (children:=[(-2,5),(-2,6),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1861 room, tinyNode107_14_1862 room, (liftBudget (tinyNode107_14_1668 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2025 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (1,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4216 g))

theorem tinyNode107_14_2026 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(1,8))
    (children:=[(-1,5),(-1,7),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1863 room, tinyNode107_14_1864 room, (liftBudget (tinyNode107_14_1669 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2027 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10))
    (children:=[(-1,7),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1609 room) (by decide)), tinyNode107_14_1824 room, True.intro⟩

theorem tinyNode107_14_2028 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,8)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-5,8))
    (children:=[(-3,4),(-3,5),(-2,4),(-2,6),(-1,5),(-1,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1651 room) (by decide)), tinyNode107_14_1848 room, (liftBudget (tinyNode107_14_1652 room) (by decide)), tinyNode107_14_1850 room, tinyNode107_14_1852 room, tinyNode107_14_1853 room, True.intro⟩

theorem tinyNode107_14_2029 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,8)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-5,8))
    (children:=[(-3,5),(-3,7),(-2,7),(-1,5),(-1,6),(-1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1848 room, tinyNode107_14_1849 room, tinyNode107_14_1851 room, tinyNode107_14_1852 room, tinyNode107_14_1853 room, tinyNode107_14_1854 room, True.intro⟩

theorem tinyNode107_14_2030 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,8)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-5,8))
    (children:=[(-3,7),(-2,6),(-1,6),(-1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1849 room, tinyNode107_14_1850 room, tinyNode107_14_1853 room, tinyNode107_14_1854 room, True.intro⟩

theorem tinyNode107_14_2031 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,9))
    (children:=[(-1,7),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1825 room, (liftBudget (tinyNode107_14_1616 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2032 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,7))
    (children:=[(-2,5),(-2,6),(-1,5),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1873 room, tinyNode107_14_1874 room, (liftBudget (tinyNode107_14_1675 room) (by decide)), (liftBudget (tinyNode107_14_1677 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2033 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2971 g))

theorem tinyNode107_14_2034 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,10)) (tr a (1,5)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10))
    (children:=[(0,4),(0,5),(0,6),(1,4),(1,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1352 room) (by decide)), (liftBudget (tinyNode107_14_1619 room) (by decide)), (liftBudget (tinyNode107_14_1620 room) (by decide)), (liftBudget (tinyNode107_14_1353 room) (by decide)), tinyNode107_14_1827 room, True.intro⟩

theorem tinyNode107_14_2035 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (2,10)) (tr a (1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,8))
    (children:=[(0,5),(0,7),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1876 room, tinyNode107_14_1877 room, (liftBudget (tinyNode107_14_1679 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2036 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (3,8)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-5,8))
    (children:=[(-3,5),(-3,7),(-2,7),(-1,5),(-1,6),(-1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1848 room, tinyNode107_14_1849 room, tinyNode107_14_1851 room, tinyNode107_14_1852 room, tinyNode107_14_1853 room, tinyNode107_14_1854 room, True.intro⟩

theorem tinyNode107_14_2037 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (3,8)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-5,8))
    (children:=[(-3,7),(-2,6),(-1,6),(-1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1849 room, tinyNode107_14_1850 room, tinyNode107_14_1853 room, tinyNode107_14_1854 room, True.intro⟩

theorem tinyNode107_14_2038 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8))
    (children:=[(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1883 room, tinyNode107_14_1884 room, (liftBudget (tinyNode107_14_1686 room) (by decide)), tinyNode107_14_1885 room, (liftBudget (tinyNode107_14_1687 room) (by decide)), tinyNode107_14_1887 room, True.intro⟩

theorem tinyNode107_14_2039 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (3,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-13,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5203 g))

theorem tinyNode107_14_2040 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,11)) (tr a (-3,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(0,4),(0,5),(1,3),(1,5),(2,3),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1656 room) (by decide)), (liftBudget (tinyNode107_14_1657 room) (by decide)), (liftBudget (tinyNode107_14_1411 room) (by decide)), (liftBudget (tinyNode107_14_1659 room) (by decide)), (liftBudget (tinyNode107_14_1412 room) (by decide)), tinyNode107_14_1856 room, tinyNode107_14_1857 room, True.intro⟩

theorem tinyNode107_14_2041 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,11)) (tr a (-3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(0,4),(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1656 room) (by decide)), (liftBudget (tinyNode107_14_1657 room) (by decide)), (liftBudget (tinyNode107_14_1658 room) (by decide)), tinyNode107_14_1856 room, tinyNode107_14_1857 room, True.intro⟩

theorem tinyNode107_14_2042 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,11)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,11)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1892 room, tinyNode107_14_1893 room, tinyNode107_14_1894 room, True.intro⟩

theorem tinyNode107_14_2043 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (-2,6)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5004 g))

theorem tinyNode107_14_2044 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (-2,11)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-12,12,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4995 g))

theorem tinyNode107_14_2045 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (1,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(1,10))
    (children:=[(-2,6),(-1,6),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1384 room) (by decide)), (liftBudget (tinyNode107_14_1644 room) (by decide)), (liftBudget (tinyNode107_14_1385 room) (by decide)), tinyNode107_14_1845 room, True.intro⟩

theorem tinyNode107_14_2046 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9))
    (children:=[(-1,5),(-1,6),(-1,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1903 room, tinyNode107_14_1904 room, tinyNode107_14_1905 room, tinyNode107_14_1906 room, tinyNode107_14_1907 room, tinyNode107_14_1908 room, True.intro⟩

theorem tinyNode107_14_2047 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9))
    (children:=[(-1,7),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1905 room, tinyNode107_14_1908 room, True.intro⟩

theorem tinyNode107_14_2048 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(2,10))
    (children:=[(-2,5),(-2,7),(-1,5),(0,5),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1647 room) (by decide)), tinyNode107_14_1846 room, (liftBudget (tinyNode107_14_1648 room) (by decide)), (liftBudget (tinyNode107_14_1397 room) (by decide)), (liftBudget (tinyNode107_14_1649 room) (by decide)), (liftBudget (tinyNode107_14_1650 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2049 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(2,7))
    (children:=[(-1,5),(-1,6),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1914 room, tinyNode107_14_1915 room, (liftBudget (tinyNode107_14_1719 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2050 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4216 g))

theorem tinyNode107_14_2051 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,10)) (tr a (1,6)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(2,8))
    (children:=[(0,5),(0,7),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1916 room, tinyNode107_14_1917 room, (liftBudget (tinyNode107_14_1720 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2052 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,10)) (tr a (1,8)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(2,10))
    (children:=[(0,7),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1650 room) (by decide)), tinyNode107_14_1847 room, True.intro⟩

theorem tinyNode107_14_2053 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(-2,4))
    (children:=[(0,3),(0,5),(1,3),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1165 room) (by decide)), tinyNode107_14_1898 room, (liftBudget (tinyNode107_14_1167 room) (by decide)), tinyNode107_14_1899 room, True.intro⟩

theorem tinyNode107_14_2054 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(3,7))
    (children:=[(-1,4),(-1,5),(-1,6),(0,6),(1,4),(1,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1724 room) (by decide)), tinyNode107_14_1923 room, tinyNode107_14_1924 room, (liftBudget (tinyNode107_14_1725 room) (by decide)), (liftBudget (tinyNode107_14_1726 room) (by decide)), (liftBudget (tinyNode107_14_1727 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2055 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,9)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=false) (c:=⟨-12,12,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4843 g))

theorem tinyNode107_14_2056 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,9)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=false) (c:=⟨-10,10,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4844 g))

theorem tinyNode107_14_2057 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2971 g))

theorem tinyNode107_14_2058 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (-3,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(0,4),(0,5),(1,3),(1,5),(2,3),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1656 room) (by decide)), (liftBudget (tinyNode107_14_1657 room) (by decide)), (liftBudget (tinyNode107_14_1411 room) (by decide)), (liftBudget (tinyNode107_14_1659 room) (by decide)), (liftBudget (tinyNode107_14_1412 room) (by decide)), tinyNode107_14_1856 room, tinyNode107_14_1857 room, True.intro⟩

theorem tinyNode107_14_2059 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (-3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(0,4),(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1656 room) (by decide)), (liftBudget (tinyNode107_14_1657 room) (by decide)), (liftBudget (tinyNode107_14_1658 room) (by decide)), tinyNode107_14_1856 room, tinyNode107_14_1857 room, True.intro⟩

theorem tinyNode107_14_2060 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (-3,8)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-2) (m:=true) (c:=⟨-12,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5193 g))

theorem tinyNode107_14_2061 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (-3,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-12,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5188 g))

theorem tinyNode107_14_2062 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (-3,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-12,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5189 g))

theorem tinyNode107_14_2063 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(1,10))
    (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1094 room) (by decide)), (liftBudget (tinyNode107_14_1428 room) (by decide)), (liftBudget (tinyNode107_14_1671 room) (by decide)), (liftBudget (tinyNode107_14_1429 room) (by decide)), tinyNode107_14_1870 room, True.intro⟩

theorem tinyNode107_14_2064 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(1,10))
    (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1428 room) (by decide)), (liftBudget (tinyNode107_14_1671 room) (by decide)), tinyNode107_14_1869 room, (liftBudget (tinyNode107_14_1672 room) (by decide)), tinyNode107_14_1871 room, True.intro⟩

theorem tinyNode107_14_2065 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (2,8)) (tr a (1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,8))
    (children:=[(0,5),(0,7),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1876 room, tinyNode107_14_1877 room, (liftBudget (tinyNode107_14_1679 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2066 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(0,11)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1927 room, tinyNode107_14_1928 room, tinyNode107_14_1929 room, True.intro⟩

theorem tinyNode107_14_2067 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (3,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,3),(-2,4),(-2,5),(-1,3),(-1,5),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1537 room) (by decide)), tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1538 room) (by decide)), (liftBudget (tinyNode107_14_1770 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2068 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (0,11)) (tr a (3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1769 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2069 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,9)) (tr a (3,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=16) (u:=(1,9)) (t:=(-3,10))
    (children:=[(-2,6),(-2,8),(-1,6),(-1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1937 room, tinyNode107_14_1938 room, (liftBudget (tinyNode107_14_1750 room) (by decide)), tinyNode107_14_1939 room, True.intro⟩

#print axioms tinyNode107_14_2069
end OMA.S_oeis_a225551.SolUpper107
