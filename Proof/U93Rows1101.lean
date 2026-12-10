import U92Receivers
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows1000
import U93Rows1001
import U93Rows1002

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 11 (tr a (-7,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2044 fit),
    True.intro⟩

theorem seat93_2049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1861 fit),
    True.intro⟩

theorem seat93_2050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1785 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1787 fit),
    True.intro⟩

theorem seat93_2057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-6,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-6,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2056 fit),
    True.intro⟩

theorem seat93_2066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2060 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2065 fit),
    True.intro⟩

theorem seat93_2077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-6,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2076 fit),
    True.intro⟩

theorem seat93_2087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-7,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2079 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2086 fit),
    True.intro⟩

theorem seat93_2097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-5,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2093 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2096 fit),
    True.intro⟩

theorem seat93_2108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,12⟩) :
    Win n 11 (tr a (-7,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2107 fit),
    True.intro⟩

theorem seat93_2110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,11⟩) :
    Win n 11 (tr a (-5,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1815 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1816 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1824 fit),
    True.intro⟩

theorem seat93_2120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,11⟩) :
    Win n 11 (tr a (-6,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2119 fit),
    True.intro⟩

theorem seat93_2121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 11 (tr a (-6,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2044 fit),
    True.intro⟩

theorem seat93_2144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2143 fit),
    True.intro⟩

theorem seat93_2148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-6,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-6,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2056 fit),
    True.intro⟩

theorem seat93_2149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-6,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1898 fit),
    True.intro⟩

theorem seat93_2159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-8,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2158 fit),
    True.intro⟩

theorem seat93_2161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1898 fit),
    True.intro⟩

theorem seat93_2164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2162 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2112 fit),
    True.intro⟩

theorem seat93_2165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-6,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2076 fit),
    True.intro⟩

theorem seat93_2166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,11⟩) :
    Win n 11 (tr a (-7,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2119 fit),
    True.intro⟩

theorem seat93_2168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-8,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2158 fit),
    True.intro⟩

theorem seat93_2169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-8,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2079 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2086 fit),
    True.intro⟩

theorem seat93_2178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-10,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,8)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2170 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2086 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2177 fit),
    True.intro⟩

theorem seat93_2182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-4,7)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2162 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2112 fit),
    True.intro⟩

theorem seat93_2183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-4,7)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1420 fit),
    True.intro⟩

theorem seat93_2184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-5,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2093 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2096 fit),
    True.intro⟩

theorem seat93_2186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-6,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2093 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2096 fit),
    True.intro⟩

theorem seat93_2202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-8,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2201 fit),
    True.intro⟩

theorem seat93_2250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2236 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2248 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2249 fit),
    True.intro⟩

theorem seat93_2253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2252 fit),
    True.intro⟩

theorem seat93_2256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-1,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_2316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-4,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_2321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 11 (tr a (-4,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_2325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 11 (tr a (-6,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2324 fit),
    True.intro⟩

theorem seat93_2328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-6,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2324 fit),
    True.intro⟩

theorem seat93_2401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-8,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2400 fit),
    True.intro⟩

theorem seat93_2409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-6,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2324 fit),
    True.intro⟩

theorem seat93_2435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-7,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2434 fit),
    True.intro⟩

theorem seat93_2470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 11 (tr a (-7,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2469 fit),
    True.intro⟩

theorem seat93_2478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-8,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2400 fit),
    True.intro⟩

theorem seat93_2509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 11 (tr a (-6,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2469 fit),
    True.intro⟩

theorem seat93_2577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2576 fit),
    True.intro⟩

theorem seat93_2620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (-3,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1270 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1282 fit),
    True.intro⟩

theorem seat93_2621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 11 (tr a (-3,7)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(4,6)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    True.intro⟩

theorem seat93_2622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-4,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1420 fit),
    True.intro⟩

theorem seat93_2623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-5,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_382 fit),
    True.intro⟩

theorem seat93_2633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-6,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2626 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2627 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2631 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2632 fit),
    True.intro⟩

theorem seat93_2641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,11⟩) :
    Win n 11 (tr a (-5,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1815 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1816 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1824 fit),
    True.intro⟩

theorem seat93_2642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-7,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_815 fit),
    True.intro⟩

theorem seat93_2665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2648 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2649 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2664 fit),
    True.intro⟩

theorem seat93_2673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-4,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2017 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2018 fit),
    True.intro⟩

theorem seat93_2674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-4,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1420 fit),
    True.intro⟩

theorem seat93_2675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-6,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_355 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_786 fit),
    True.intro⟩

theorem seat93_2684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-7,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2677 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2683 fit),
    True.intro⟩

theorem seat93_2685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-7,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2626 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2627 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2631 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2632 fit),
    True.intro⟩

theorem seat93_2692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,11⟩) :
    Win n 11 (tr a (-9,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2686 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2632 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2691 fit),
    True.intro⟩

theorem seat93_2703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2698 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2699 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2702 fit),
    True.intro⟩

theorem seat93_2744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2742 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2743 fit),
    True.intro⟩

theorem seat93_2748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2746 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2747 fit),
    True.intro⟩

theorem seat93_2750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2742 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2743 fit),
    True.intro⟩

theorem seat93_2751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1882 fit),
    True.intro⟩

theorem seat93_2773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2772 fit),
    True.intro⟩

theorem seat93_2801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1223 fit),
    True.intro⟩

theorem seat93_2806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 11 (tr a (0,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1223 fit),
    True.intro⟩

theorem seat93_2807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1572 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1577 fit),
    True.intro⟩

theorem seat93_2811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2808 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2810 fit),
    True.intro⟩

theorem seat93_2820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2819 fit),
    True.intro⟩

theorem seat93_2902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_2911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,10)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2903 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2904 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2909 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2910 fit),
    True.intro⟩

theorem seat93_2915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,10)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2912 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2914 fit),
    True.intro⟩

theorem seat93_2921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_2956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-5,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-5,10)) (children:=[(-1,3),(-1,4),(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2927 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2928 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2955 fit),
    True.intro⟩

theorem seat93_2962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,10)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2909 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2910 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2904 fit),
    True.intro⟩

theorem seat93_2965 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,10⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,10)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2912 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2914 fit),
    True.intro⟩

theorem seat93_2987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2986 fit),
    True.intro⟩

theorem seat93_2990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,10⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2236 fit),
    True.intro⟩

theorem seat93_2993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2989 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2236 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1577 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2992 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2248 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2249 fit),
    True.intro⟩

theorem seat93_2994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2236 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2248 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2249 fit),
    True.intro⟩

theorem seat93_3002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3001 fit),
    True.intro⟩

theorem seat93_3011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3006 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3009 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3010 fit),
    True.intro⟩

theorem seat93_3012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2808 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2810 fit),
    True.intro⟩

theorem seat93_3015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3014 fit),
    True.intro⟩

theorem seat93_3026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2745 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3025 fit),
    True.intro⟩

theorem seat93_3045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (0,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1684 fit),
    True.intro⟩

theorem seat93_3046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (0,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_3047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-1,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1854 fit),
    True.intro⟩

theorem seat93_3057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3050 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3051 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    True.intro⟩

theorem seat93_3058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,12⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3051 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    True.intro⟩

theorem seat93_3064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3063 fit),
    True.intro⟩

theorem seat93_3072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3071 fit),
    True.intro⟩

theorem seat93_3073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1874 fit),
    True.intro⟩

theorem seat93_3076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2986 fit),
    True.intro⟩

theorem seat93_3079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1598 fit),
    True.intro⟩

theorem seat93_3083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3081 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3082 fit),
    True.intro⟩

theorem seat93_3092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (0,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3089 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3091 fit),
    True.intro⟩

theorem seat93_3096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3093 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3071 fit),
    True.intro⟩

theorem seat93_3097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3071 fit),
    True.intro⟩

theorem seat93_3100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2986 fit),
    True.intro⟩

theorem seat93_3121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (0,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3089 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3091 fit),
    True.intro⟩

theorem seat93_3122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (0,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3051 fit),
    True.intro⟩

theorem seat93_3123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1845 fit),
    True.intro⟩

theorem seat93_3128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3126 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3074 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3127 fit),
    True.intro⟩

theorem seat93_3131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2252 fit),
    True.intro⟩

theorem seat93_3132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_3134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-2,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_3136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1700 fit),
    True.intro⟩

theorem seat93_3137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1785 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1787 fit),
    True.intro⟩

theorem seat93_3182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3063 fit),
    True.intro⟩

theorem seat93_3183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-1,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3051 fit),
    True.intro⟩

theorem seat93_3188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3184 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3187 fit),
    True.intro⟩

theorem seat93_3190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (0,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3051 fit),
    True.intro⟩

theorem seat93_3191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (0,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    True.intro⟩

theorem seat93_3193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2808 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2810 fit),
    True.intro⟩

theorem seat93_3197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-3,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_748 fit),
    True.intro⟩

theorem seat93_3199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1909 fit),
    True.intro⟩

theorem seat93_3200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1992 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1995 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1997 fit),
    True.intro⟩

theorem seat93_3229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3228 fit),
    True.intro⟩

theorem seat93_3238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3230 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3231 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3237 fit),
    True.intro⟩

theorem seat93_3242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3241 fit),
    True.intro⟩

theorem seat93_3295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3294 fit),
    True.intro⟩

theorem seat93_3310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    True.intro⟩

theorem seat93_3311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 11 (tr a (-3,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1700 fit),
    True.intro⟩

theorem seat93_3313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (0,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    True.intro⟩

theorem seat93_3325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 11 (tr a (0,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3322 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3323 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1912 fit),
    True.intro⟩

theorem seat93_3344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(0,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3343 fit),
    True.intro⟩

theorem seat93_3350 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (0,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3347 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3349 fit),
    True.intro⟩

theorem seat93_3352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 11 (tr a (-2,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-2,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3351 fit),
    True.intro⟩

theorem seat93_3356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3354 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3309 fit),
    True.intro⟩

theorem seat93_3357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3309 fit),
    True.intro⟩

theorem seat93_3358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-1,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1684 fit),
    True.intro⟩

#print axioms seat93_3358

end OMA.S_oeis_a225551.SolUpper93
