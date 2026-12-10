import U107TinyData14_33
import U107TinyData14_41
import U107TinyData14_42
import U107TinyData14_43
import U107TinyData14_44
import U107TinyData14_45
import U107TinyData14_46
import U91Base
import U93Rows1900
import U93Rows1901

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_2162 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (-1,11)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,10))
    (children:=[(-1,8),(1,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2113 room, (liftBudget (tinyNode107_14_2016 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2163 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (0,10)) (tr a (-2,5)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,10)) (t:=(-2,11))
    (children:=[(-1,7),(-1,8),(0,7),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1901 room) (by decide)), tinyNode107_14_2126 room, (liftBudget (tinyNode107_14_2044 room) (by decide)), (liftBudget (tinyNode107_14_1902 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2164 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (0,10)) (tr a (3,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=18) (u:=(1,9)) (t:=(3,10))
    (children:=[(-2,6),(-2,7),(-2,8),(-1,8),(0,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1943 room) (by decide)), (liftBudget (tinyNode107_14_2069 room) (by decide)), tinyNode107_14_2138 room, (liftBudget (tinyNode107_14_2070 room) (by decide)), (liftBudget (tinyNode107_14_1518 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2165 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (0,11)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(0,11)) (t:=(2,8))
    (children:=[(-1,6),(-1,7),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2134 room, tinyNode107_14_2135 room, (liftBudget (tinyNode107_14_2065 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2166 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (0,11)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(0,11)) (t:=(0,10))
    (children:=[(-1,8),(1,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2128 room, tinyNode107_14_2129 room, True.intro⟩

theorem tinyNode107_14_2167 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (0,11)) (tr a (3,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-1,10)) (t:=(3,10))
    (children:=[(-1,5),(-1,7),(0,5),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2118 room, tinyNode107_14_2119 room, (liftBudget (tinyNode107_14_2038 room) (by decide)), (liftBudget (tinyNode107_14_1888 room) (by decide)), (liftBudget (tinyNode107_14_1889 room) (by decide)), (liftBudget (tinyNode107_14_2039 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2168 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (0,11)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(0,11)) (t:=(0,10))
    (children:=[(-1,8),(1,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2128 room, tinyNode107_14_2129 room, True.intro⟩

theorem tinyNode107_14_2169 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (1,10)) (tr a (-2,5)) (tr a (-1,9)) := by
  apply checkedMove91 (k:=18) (u:=(1,10)) (t:=(-2,11))
    (children:=[(-1,8),(0,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2139 room, (liftBudget (tinyNode107_14_2081 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2170 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (1,10)) (tr a (3,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=18) (u:=(1,9)) (t:=(3,10))
    (children:=[(-2,6),(-2,7),(-2,8),(-1,8),(0,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1943 room) (by decide)), (liftBudget (tinyNode107_14_2069 room) (by decide)), tinyNode107_14_2138 room, (liftBudget (tinyNode107_14_2070 room) (by decide)), (liftBudget (tinyNode107_14_1518 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2171 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (1,11)) (tr a (-1,7)) (tr a (1,8)) := by
  apply checkedMove91 (k:=18) (u:=(1,10)) (t:=(-1,7))
    (children:=[(2,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2140 room, True.intro⟩

theorem tinyNode107_14_2172 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (1,11)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(0,10)) (t:=(2,10))
    (children:=[(-1,6),(-1,8),(0,6),(1,6),(1,7),(1,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2048 room) (by decide)), tinyNode107_14_2127 room, (liftBudget (tinyNode107_14_2049 room) (by decide)), (liftBudget (tinyNode107_14_2051 room) (by decide)), (liftBudget (tinyNode107_14_1922 room) (by decide)), (liftBudget (tinyNode107_14_2052 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2173 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (2,9)) (tr a (1,10)) (tr a (-2,9)) := by
  simpa [place91] using
    (link91 (k:=19) (d:=-2) (m:=true) (c:=⟨-13,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_7296 g))

theorem tinyNode107_14_2174 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (2,9)) (tr a (3,10)) (tr a (-2,9)) := by
  simpa [place91] using
    (link91 (k:=19) (d:=-2) (m:=true) (c:=⟨-13,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2289 g))

theorem tinyNode107_14_2175 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (2,10)) (tr a (1,10)) (tr a (-2,9)) := by
  simpa [place91] using
    (link91 (k:=19) (d:=-2) (m:=true) (c:=⟨-15,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4774 g))

theorem tinyNode107_14_2176 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (2,10)) (tr a (1,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=18) (u:=(2,10)) (t:=(-5,10))
    (children:=[(-2,6),(-2,8),(-1,8),(0,6),(0,7),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2097 room) (by decide)), tinyNode107_14_2151 room, tinyNode107_14_2152 room, (liftBudget (tinyNode107_14_1979 room) (by decide)), (liftBudget (tinyNode107_14_2098 room) (by decide)), tinyNode107_14_2153 room, True.intro⟩

theorem tinyNode107_14_2177 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 19 (tr a (2,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(2,10)) (t:=(2,9))
    (children:=[(-1,7),(-1,8),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2157 room, tinyNode107_14_2158 room, (liftBudget (tinyNode107_14_1995 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2178 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (0,10)) (tr a (3,10)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=19) (u:=(0,10)) (t:=(-2,5))
    (children:=[(-1,7),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1900 room) (by decide)), tinyNode107_14_2163 room, True.intro⟩

theorem tinyNode107_14_2179 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (1,10)) (tr a (3,10)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=19) (u:=(1,10)) (t:=(-2,5))
    (children:=[(-1,7),(-1,9),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1947 room) (by decide)), tinyNode107_14_2169 room, (liftBudget (tinyNode107_14_2078 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2180 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (1,10)) (tr a (3,10)) (tr a (-1,9)) := by
  apply checkedMove91 (k:=19) (u:=(2,9)) (t:=(3,10))
    (children:=[(-2,8),(-2,9),(-1,8),(0,8),(0,9)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2149 room) (by decide)), tinyNode107_14_2174 room, (liftBudget (tinyNode107_14_2150 room) (by decide)), (liftBudget (tinyNode107_14_2095 room) (by decide)), (liftBudget (tinyNode107_14_2096 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2181 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (1,11)) (tr a (1,10)) (tr a (-1,9)) := by
  apply checkedMove91 (k:=19) (u:=(2,10)) (t:=(1,10))
    (children:=[(-2,8),(-2,9),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2154 room) (by decide)), tinyNode107_14_2175 room, (liftBudget (tinyNode107_14_2156 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2182 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (1,11)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(1,11)) (t:=(-1,7))
    (children:=[(1,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2171 room, True.intro⟩

theorem tinyNode107_14_2183 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (1,11)) (tr a (3,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=19) (u:=(1,10)) (t:=(3,10))
    (children:=[(-1,5),(-1,7),(0,5),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2085 room) (by decide)), tinyNode107_14_2170 room, (liftBudget (tinyNode107_14_1959 room) (by decide)), (liftBudget (tinyNode107_14_1960 room) (by decide)), (liftBudget (tinyNode107_14_2086 room) (by decide)), (liftBudget (tinyNode107_14_2087 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2184 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (2,10)) (tr a (1,10)) (tr a (-1,9)) := by
  apply checkedMove91 (k:=19) (u:=(2,9)) (t:=(1,10))
    (children:=[(-2,8),(-2,9),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2148 room) (by decide)), tinyNode107_14_2173 room, (liftBudget (tinyNode107_14_2094 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2185 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (2,11)) (tr a (1,10)) (tr a (-1,9)) := by
  apply checkedMove91 (k:=19) (u:=(2,10)) (t:=(1,10))
    (children:=[(-2,8),(-2,9),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2154 room) (by decide)), tinyNode107_14_2175 room, (liftBudget (tinyNode107_14_2156 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2186 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 20 (tr a (2,11)) (tr a (3,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=19) (u:=(1,10)) (t:=(3,10))
    (children:=[(-1,5),(-1,7),(0,5),(1,5),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2085 room) (by decide)), tinyNode107_14_2170 room, (liftBudget (tinyNode107_14_1959 room) (by decide)), (liftBudget (tinyNode107_14_1960 room) (by decide)), (liftBudget (tinyNode107_14_2086 room) (by decide)), (liftBudget (tinyNode107_14_2087 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2187 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 21 (tr a (0,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(0,10)) (t:=(3,10))
    (children:=[(-1,7),(-1,8),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2164 room) (by decide)), tinyNode107_14_2178 room, (liftBudget (tinyNode107_14_2057 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2188 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 21 (tr a (1,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(0,10)) (t:=(3,10))
    (children:=[(-1,7),(-1,8),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2164 room) (by decide)), tinyNode107_14_2178 room, (liftBudget (tinyNode107_14_2057 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2189 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 21 (tr a (1,11)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(1,11)) (t:=(1,10))
    (children:=[(-1,9),(0,8)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_2181 room, (liftBudget (tinyNode107_14_2145 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2190 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 21 (tr a (2,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(2,10)) (t:=(1,10))
    (children:=[(-1,7),(-1,9),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2176 room) (by decide)), tinyNode107_14_2184 room, (liftBudget (tinyNode107_14_2155 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2191 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 21 (tr a (2,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(1,10)) (t:=(3,10))
    (children:=[(-1,7),(-1,8),(-1,9),(1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2170 room) (by decide)), tinyNode107_14_2179 room, tinyNode107_14_2180 room, (liftBudget (tinyNode107_14_2087 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2192 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 22 (tr a (2,11)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(2,11)) (t:=(1,10))
    (children:=[(-1,9),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_2185 room) (by decide)), tinyNode107_14_2190 room, True.intro⟩

#print axioms tinyNode107_14_2192
end OMA.S_oeis_a225551.SolUpper107
