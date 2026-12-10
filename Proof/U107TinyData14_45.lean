import U107TinyData14_28
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_38
import U107TinyData14_39
import U107TinyData14_40
import U107TinyData14_42
import U107TinyData14_43
import U91Base
import U93Rows1700
import U93Rows1701
import U93Rows1800

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_2070 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,9)) (tr a (3,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=true) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3652 g))

theorem tinyNode107_14_2071 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=true) (c:=⟨-13,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3164 g))

theorem tinyNode107_14_2072 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=true) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3166 g))

theorem tinyNode107_14_2073 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-12,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6037 g))

theorem tinyNode107_14_2074 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_6035 g))

theorem tinyNode107_14_2075 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-12,11,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6031 g))

theorem tinyNode107_14_2076 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-12,12,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6032 g))

theorem tinyNode107_14_2077 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-4,9)) (tr a (1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-10,10,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_6033 g))

theorem tinyNode107_14_2078 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-2,5)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(-2,8))
    (children:=[(0,7),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1948 room, tinyNode107_14_1949 room, True.intro⟩

theorem tinyNode107_14_2079 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-2,9)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-12,12,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4843 g))

theorem tinyNode107_14_2080 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-2,9)) (tr a (1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-10,10,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4844 g))

theorem tinyNode107_14_2081 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-2,11)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-12,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2843 g))

theorem tinyNode107_14_2082 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (-1,6)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5004 g))

theorem tinyNode107_14_2083 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (0,10)) (tr a (2,7)) := by
  apply checkedMove91 (k:=16) (u:=(2,9)) (t:=(0,10))
    (children:=[(1,6),(1,7),(2,6),(3,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1565 room) (by decide)), tinyNode107_14_1974 room, (liftBudget (tinyNode107_14_1792 room) (by decide)), (liftBudget (tinyNode107_14_1566 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2084 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1767 room) (by decide)), tinyNode107_14_1952 room, (liftBudget (tinyNode107_14_1535 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2085 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (3,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1769 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2086 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (3,10)) (tr a (1,6)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,7))
    (children:=[(0,5),(0,6),(2,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1955 room, tinyNode107_14_1956 room, (liftBudget (tinyNode107_14_1773 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2087 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (3,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4216 g))

theorem tinyNode107_14_2088 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (3,11)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-12,12,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4995 g))

theorem tinyNode107_14_2089 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,10)) (tr a (3,11)) (tr a (1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-10,10,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5007 g))

theorem tinyNode107_14_2090 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,11)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(1,11)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1962 room, tinyNode107_14_1963 room, tinyNode107_14_1964 room, True.intro⟩

theorem tinyNode107_14_2091 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,11)) (tr a (3,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,3),(-2,4),(-2,5),(-1,3),(-1,5),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1537 room) (by decide)), tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1538 room) (by decide)), (liftBudget (tinyNode107_14_1770 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2092 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (1,11)) (tr a (3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1769 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2093 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,9)) (tr a (1,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=16) (u:=(2,9)) (t:=(-2,10))
    (children:=[(-1,6),(-1,8),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1971 room, tinyNode107_14_1972 room, (liftBudget (tinyNode107_14_1791 room) (by decide)), tinyNode107_14_1973 room, True.intro⟩

theorem tinyNode107_14_2094 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,9)) (tr a (1,10)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_7294 g))

theorem tinyNode107_14_2095 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,9)) (tr a (3,10)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_2231 g))

theorem tinyNode107_14_2096 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,9)) (tr a (3,10)) (tr a (0,9)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-9,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2232 g))

theorem tinyNode107_14_2097 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-5,10)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=16) (u:=(2,10)) (t:=(-3,8))
    (children:=[(-2,5),(-1,5),(-1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1802 room) (by decide)), tinyNode107_14_1989 room, tinyNode107_14_1990 room, True.intro⟩

theorem tinyNode107_14_2098 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-5,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(2,10)) (t:=(-3,8))
    (children:=[(-1,7),(0,6),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1990 room, tinyNode107_14_1991 room, tinyNode107_14_1992 room, tinyNode107_14_1993 room, True.intro⟩

theorem tinyNode107_14_2099 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-4,9)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-2) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3148 g))

theorem tinyNode107_14_2100 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-4,9)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=true) (c:=⟨-13,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3147 g))

theorem tinyNode107_14_2101 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-4,9)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=true) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3253 g))

theorem tinyNode107_14_2102 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-4,9)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3115 g))

theorem tinyNode107_14_2103 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-4,9)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3118 g))

theorem tinyNode107_14_2104 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (-1,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2971 g))

theorem tinyNode107_14_2105 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (2,8)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=16) (u:=(2,10)) (t:=(-4,8))
    (children:=[(-2,5),(-2,7),(-1,7),(0,5),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1980 room, tinyNode107_14_1981 room, tinyNode107_14_1983 room, tinyNode107_14_1984 room, tinyNode107_14_1985 room, tinyNode107_14_1986 room, True.intro⟩

theorem tinyNode107_14_2106 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (2,8)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=16) (u:=(2,10)) (t:=(-4,8))
    (children:=[(-2,7),(-1,6),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1981 room, tinyNode107_14_1982 room, tinyNode107_14_1985 room, tinyNode107_14_1986 room, True.intro⟩

theorem tinyNode107_14_2107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (2,8)) (tr a (1,6)) := by
  apply checkedMove91 (k:=16) (u:=(2,9)) (t:=(2,8))
    (children:=[(0,5),(0,7),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1798 room) (by decide)), tinyNode107_14_1976 room, (liftBudget (tinyNode107_14_1570 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,10)) (tr a (3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(2,10)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1996 room, tinyNode107_14_1997 room, (liftBudget (tinyNode107_14_1807 room) (by decide)), (liftBudget (tinyNode107_14_1808 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2109 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,11)) (tr a (3,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,3),(-2,4),(-2,5),(-1,3),(-1,5),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1537 room) (by decide)), tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1538 room) (by decide)), (liftBudget (tinyNode107_14_1770 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2110 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,11)) (tr a (3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=16) (u:=(1,10)) (t:=(3,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1953 room, tinyNode107_14_1954 room, (liftBudget (tinyNode107_14_1769 room) (by decide)), (liftBudget (tinyNode107_14_1771 room) (by decide)), (liftBudget (tinyNode107_14_1772 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2111 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (2,11)) (tr a (3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=16) (u:=(2,11)) (t:=(-1,6))
    (children:=[(0,1),(0,3),(1,1),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1592 room) (by decide)), (liftBudget (tinyNode107_14_1815 room) (by decide)), (liftBudget (tinyNode107_14_1309 room) (by decide)), (liftBudget (tinyNode107_14_1593 room) (by decide)), tinyNode107_14_1998 room, True.intro⟩

theorem tinyNode107_14_2112 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-2,10)) (tr a (2,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(2,10))
    (children:=[(-2,5),(-2,7),(-1,5),(0,5),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1617 room) (by decide)), tinyNode107_14_2007 room, (liftBudget (tinyNode107_14_1618 room) (by decide)), (liftBudget (tinyNode107_14_1619 room) (by decide)), (liftBudget (tinyNode107_14_1620 room) (by decide)), (liftBudget (tinyNode107_14_1826 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2113 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-2,10)) (tr a (2,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=18) (d:=-1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4218 g))

theorem tinyNode107_14_2114 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-2,11)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-2,11)) (t:=(-3,6))
    (children:=[(-1,5),(0,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1840 room) (by decide)), (liftBudget (tinyNode107_14_1841 room) (by decide)), tinyNode107_14_2017 room, tinyNode107_14_2018 room, True.intro⟩

theorem tinyNode107_14_2115 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 18 (tr a (-2,11)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(1,10))
    (children:=[(-1,5),(-1,6),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1830 room) (by decide)), (liftBudget (tinyNode107_14_1831 room) (by decide)), tinyNode107_14_2010 room, tinyNode107_14_2011 room, (liftBudget (tinyNode107_14_1833 room) (by decide)), True.intro⟩

#print axioms tinyNode107_14_2115
end OMA.S_oeis_a225551.SolUpper107
