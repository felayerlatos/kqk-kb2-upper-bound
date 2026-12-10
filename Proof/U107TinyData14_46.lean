import U107TinyData14_29
import U107TinyData14_35
import U107TinyData14_39
import U107TinyData14_40
import U107TinyData14_41
import U107TinyData14_42
import U107TinyData14_43
import U107TinyData14_44
import U107TinyData14_45
import U91Base
import U93Rows1800
import U93Rows1801

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_2116 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-2,11)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(1,10))
    (children:=[(-1,6),(-1,7),(0,6),(0,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2003 room, tinyNode107_14_2004 room, tinyNode107_14_2005 room, tinyNode107_14_2006 room, True.intro⟩

theorem tinyNode107_14_2117 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-2,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,7),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2010 room, (liftBudget (tinyNode107_14_1833 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2118 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,10)) (tr a (3,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(-3,4))
    (children:=[(-2,6),(0,5),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2021 room, (liftBudget (tinyNode107_14_1855 room) (by decide)), tinyNode107_14_2022 room, True.intro⟩

theorem tinyNode107_14_2119 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,10)) (tr a (3,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(3,8))
    (children:=[(-2,6),(-2,7),(-1,6),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2036 room, tinyNode107_14_2037 room, (liftBudget (tinyNode107_14_1884 room) (by decide)), (liftBudget (tinyNode107_14_1885 room) (by decide)), (liftBudget (tinyNode107_14_1886 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2120 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,11)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1370 room) (by decide)), (liftBudget (tinyNode107_14_1633 room) (by decide)), (liftBudget (tinyNode107_14_1830 room) (by decide)), (liftBudget (tinyNode107_14_1832 room) (by decide)), tinyNode107_14_2011 room, True.intro⟩

theorem tinyNode107_14_2121 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,11)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-1,11)) (t:=(-3,6))
    (children:=[(-1,5),(0,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1890 room) (by decide)), (liftBudget (tinyNode107_14_1891 room) (by decide)), tinyNode107_14_2040 room, tinyNode107_14_2041 room, True.intro⟩

theorem tinyNode107_14_2122 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,11)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,5),(-1,6),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1830 room) (by decide)), (liftBudget (tinyNode107_14_1831 room) (by decide)), tinyNode107_14_2010 room, tinyNode107_14_2011 room, (liftBudget (tinyNode107_14_1833 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2123 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,11)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,6),(-1,7),(0,6),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1831 room) (by decide)), tinyNode107_14_2010 room, tinyNode107_14_2012 room, tinyNode107_14_2013 room, True.intro⟩

theorem tinyNode107_14_2124 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,7),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2010 room, (liftBudget (tinyNode107_14_1833 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2125 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-1,11)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(2,10))
    (children:=[(-1,5),(-1,6),(0,5),(0,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1880 room) (by decide)), tinyNode107_14_2032 room, (liftBudget (tinyNode107_14_1881 room) (by decide)), tinyNode107_14_2033 room, tinyNode107_14_2034 room, tinyNode107_14_2035 room, (liftBudget (tinyNode107_14_1882 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2126 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,10)) (tr a (-2,11)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5005 g))

theorem tinyNode107_14_2127 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,10)) (tr a (2,10)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,10)) (t:=(-2,6))
    (children:=[(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2043 room, True.intro⟩

theorem tinyNode107_14_2128 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (0,10)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(0,10))
    (children:=[(-2,7),(-1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2023 room, (liftBudget (tinyNode107_14_1860 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2129 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (0,10)) (tr a (1,8)) := by
  apply checkedMove91 (k:=17) (u:=(1,10)) (t:=(0,10))
    (children:=[(1,7),(2,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1951 room) (by decide)), tinyNode107_14_2083 room, True.intro⟩

theorem tinyNode107_14_2130 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(0,11)) (t:=(-3,6))
    (children:=[(-1,5),(0,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1925 room) (by decide)), (liftBudget (tinyNode107_14_1926 room) (by decide)), tinyNode107_14_2058 room, tinyNode107_14_2059 room, True.intro⟩

theorem tinyNode107_14_2131 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,10))
    (children:=[(-1,5),(-1,6),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1869 room) (by decide)), tinyNode107_14_2024 room, tinyNode107_14_2025 room, (liftBudget (tinyNode107_14_1871 room) (by decide)), (liftBudget (tinyNode107_14_1872 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2132 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,10))
    (children:=[(-1,6),(-1,7),(0,6),(0,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2024 room, tinyNode107_14_2025 room, tinyNode107_14_2026 room, tinyNode107_14_2027 room, True.intro⟩

theorem tinyNode107_14_2133 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,10))
    (children:=[(-1,7),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2025 room, (liftBudget (tinyNode107_14_1872 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2134 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (2,8)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(2,8))
    (children:=[(-2,5),(-2,6),(-2,7),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2028 room, tinyNode107_14_2029 room, tinyNode107_14_2030 room, (liftBudget (tinyNode107_14_1875 room) (by decide)), (liftBudget (tinyNode107_14_1876 room) (by decide)), (liftBudget (tinyNode107_14_1877 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2135 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (2,8)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=17) (u:=(0,11)) (t:=(-3,8))
    (children:=[(-2,6),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2060 room, tinyNode107_14_2061 room, tinyNode107_14_2062 room, True.intro⟩

theorem tinyNode107_14_2136 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(2,10))
    (children:=[(-1,5),(-1,6),(0,5),(0,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1880 room) (by decide)), tinyNode107_14_2032 room, (liftBudget (tinyNode107_14_1881 room) (by decide)), tinyNode107_14_2033 room, tinyNode107_14_2034 room, tinyNode107_14_2035 room, (liftBudget (tinyNode107_14_1882 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2137 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (0,11)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(0,11)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2067 room, tinyNode107_14_2068 room, (liftBudget (tinyNode107_14_1932 room) (by decide)), (liftBudget (tinyNode107_14_1933 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2138 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,9)) (tr a (3,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-2) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3654 g))

theorem tinyNode107_14_2139 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,10)) (tr a (-2,11)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2974 g))

theorem tinyNode107_14_2140 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,10)) (tr a (-1,7)) (tr a (2,8)) := by
  apply checkedMove91 (k:=17) (u:=(1,10)) (t:=(3,11))
    (children:=[(1,7),(1,8),(2,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2088 room, tinyNode107_14_2089 room, (liftBudget (tinyNode107_14_1961 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2141 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,10)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(1,10)) (t:=(-4,9))
    (children:=[(-1,5),(-1,7),(0,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1944 room) (by decide)), tinyNode107_14_2071 room, tinyNode107_14_2073 room, (liftBudget (tinyNode107_14_1946 room) (by decide)), tinyNode107_14_2075 room, tinyNode107_14_2076 room, True.intro⟩

theorem tinyNode107_14_2142 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(1,10)) (t:=(-1,6))
    (children:=[(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2082 room, True.intro⟩

theorem tinyNode107_14_2143 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(1,10)) (t:=(-4,9))
    (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7),(1,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2071 room, tinyNode107_14_2072 room, (liftBudget (tinyNode107_14_1945 room) (by decide)), tinyNode107_14_2074 room, tinyNode107_14_2075 room, tinyNode107_14_2076 room, tinyNode107_14_2077 room, True.intro⟩

theorem tinyNode107_14_2144 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(1,10)) (t:=(-2,9))
    (children:=[(-1,7),(1,7),(1,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1950 room) (by decide)), tinyNode107_14_2079 room, tinyNode107_14_2080 room, True.intro⟩

theorem tinyNode107_14_2145 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,10)) (t:=(1,10))
    (children:=[(-1,7),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2045 room, (liftBudget (tinyNode107_14_1913 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2146 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,11)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(0,10)) (t:=(2,10))
    (children:=[(-1,5),(-1,6),(0,5),(0,7),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1919 room) (by decide)), tinyNode107_14_2048 room, (liftBudget (tinyNode107_14_1920 room) (by decide)), tinyNode107_14_2050 room, (liftBudget (tinyNode107_14_1921 room) (by decide)), tinyNode107_14_2051 room, (liftBudget (tinyNode107_14_1922 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2147 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (1,11)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(1,11)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2091 room, tinyNode107_14_2092 room, (liftBudget (tinyNode107_14_1966 room) (by decide)), (liftBudget (tinyNode107_14_1967 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2148 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,9)) (tr a (1,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-2) (m:=true) (c:=⟨-13,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_7295 g))

theorem tinyNode107_14_2149 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,9)) (tr a (3,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-2) (m:=true) (c:=⟨-13,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2288 g))

theorem tinyNode107_14_2150 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,9)) (tr a (3,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-1) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2273 g))

theorem tinyNode107_14_2151 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (-5,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-2) (m:=true) (c:=⟨-14,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3258 g))

theorem tinyNode107_14_2152 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (-5,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-1) (m:=true) (c:=⟨-13,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5349 g))

theorem tinyNode107_14_2153 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(2,10)) (t:=(-1,10))
    (children:=[(0,7),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1994 room) (by decide)), tinyNode107_14_2104 room, True.intro⟩

theorem tinyNode107_14_2154 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (1,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-2) (m:=true) (c:=⟨-14,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4773 g))

theorem tinyNode107_14_2155 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(2,9)) (t:=(1,10))
    (children:=[(-1,6),(-1,7),(0,6),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1975 room) (by decide)), tinyNode107_14_2093 room, (liftBudget (tinyNode107_14_1797 room) (by decide)), tinyNode107_14_2094 room, True.intro⟩

theorem tinyNode107_14_2156 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (1,10)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=0) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4678 g))

theorem tinyNode107_14_2157 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (2,9)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=17) (u:=(2,10)) (t:=(-4,9))
    (children:=[(-2,6),(-2,8),(-1,8),(0,6),(0,7),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1987 room) (by decide)), tinyNode107_14_2099 room, tinyNode107_14_2101 room, (liftBudget (tinyNode107_14_1988 room) (by decide)), tinyNode107_14_2102 room, tinyNode107_14_2103 room, True.intro⟩

theorem tinyNode107_14_2158 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (2,9)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=17) (u:=(2,10)) (t:=(-4,9))
    (children:=[(-2,8),(-1,7),(0,7),(0,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2099 room, tinyNode107_14_2100 room, tinyNode107_14_2102 room, tinyNode107_14_2103 room, True.intro⟩

theorem tinyNode107_14_2159 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(2,10)) (t:=(2,8))
    (children:=[(-1,6),(-1,7),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2105 room, tinyNode107_14_2106 room, tinyNode107_14_2107 room, True.intro⟩

theorem tinyNode107_14_2160 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (2,11)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(2,11)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2109 room, tinyNode107_14_2110 room, (liftBudget (tinyNode107_14_1999 room) (by decide)), (liftBudget (tinyNode107_14_2000 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2161 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (-1,11)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,10))
    (children:=[(-1,6),(-1,8),(0,6),(1,6),(1,7),(1,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2112 room, tinyNode107_14_2113 room, (liftBudget (tinyNode107_14_1839 room) (by decide)), (liftBudget (tinyNode107_14_2014 room) (by decide)), (liftBudget (tinyNode107_14_2015 room) (by decide)), (liftBudget (tinyNode107_14_2016 room) (by decide)), True.intro⟩

#print axioms tinyNode107_14_2161
end OMA.S_oeis_a225551.SolUpper107
