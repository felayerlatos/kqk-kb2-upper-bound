import U92Plan04
import U92Plan08
import U93Rows1200
import U93Rows1201
import U93Rows1300
import U93Rows1301
import U94Finish
import U95Root
import U96Foot1002
import U96Foot1100
import U96Foot1200
import U96Foot1201
import U96Foot1202
import U96Foot1300
import U96Foot1301

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_1242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 14 (tr a (0,8)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    True.intro⟩

theorem seat96_1160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1234 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1241 fit),
    True.intro⟩

theorem seat96_900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(-4,7)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_909 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_961 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1005 fit),
    True.intro⟩

theorem seat96_2109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2023 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2024 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2026 fit),
    True.intro⟩

theorem seat96_2116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,2)) (children:=[(-1,3),(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1632 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1873 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1875 fit),
    True.intro⟩

theorem seat96_2113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 14 (tr a (0,8)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(3,1)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2114 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2115 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2021 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2023 fit),
    True.intro⟩

theorem seat96_2037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2021 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2022 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2026 fit),
    True.intro⟩

theorem seat96_2038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-2,8)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2012 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2013 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2015 fit),
    True.intro⟩

theorem seat96_2040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 14 (tr a (0,8)) (tr a (5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-1,2)) (children:=[(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2043 fit),
    True.intro⟩

theorem seat96_1960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1153 fit),
    True.intro⟩

theorem seat96_1072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(-4,7)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_909 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_961 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1005 fit),
    True.intro⟩

theorem seat96_1526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    True.intro⟩

theorem seat96_1415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1416 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1417 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1418 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1419 fit),
    True.intro⟩

theorem seat96_1752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-3,8)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1070 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1737 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1738 fit),
    True.intro⟩

theorem seat96_1753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 14 (tr a (-3,8)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1107 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat96_1920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(-3,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1463 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1521 fit),
    True.intro⟩

theorem seat96_1148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    True.intro⟩

theorem seat96_1424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2265 fit),
    True.intro⟩

theorem seat96_1462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(-3,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1463 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1521 fit),
    True.intro⟩

theorem seat96_1591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1592 fit),
    True.intro⟩

theorem seat96_1593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-5,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1596 fit),
    True.intro⟩

theorem seat96_1679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-2,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2265 fit),
    True.intro⟩

theorem seat96_1682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,7)) (t:=(-3,3)) (children:=[(-1,4),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1683 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1687 fit),
    True.intro⟩

theorem seat96_1688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-3,8)) (tr a (-4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1683 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1689 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1690 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1691 fit),
    True.intro⟩

theorem seat96_1694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 14 (tr a (-3,8)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1726 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1727 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2835 fit),
    True.intro⟩

theorem seat96_1731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-2,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1732 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3039 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat96_1735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1070 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1737 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1738 fit),
    True.intro⟩

theorem seat96_1739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 14 (tr a (-3,8)) (tr a (-4,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1726 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1650 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1743 fit),
    True.intro⟩

theorem seat96_1757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,7)) (children:=[(-1,4),(-1,5),(-1,6),(0,6),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1758 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2282 fit),
    True.intro⟩

theorem seat96_1826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2282 fit),
    True.intro⟩

theorem seat96_1828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1774 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1829 fit),
    True.intro⟩

theorem seat96_1602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1603 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1628 fit),
    True.intro⟩

theorem seat96_1631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,10,8⟩) :
    Win n 14 (tr a (0,8)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,2)) (children:=[(-1,3),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1632 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1635 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1639 fit),
    True.intro⟩

theorem seat96_1654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-4,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1603 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1628 fit),
    True.intro⟩

theorem seat96_1660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,10,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1419 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1418 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1416 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1417 fit),
    True.intro⟩

theorem seat96_1662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-4,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2840 fit),
    True.intro⟩

theorem seat96_1449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (1,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_270 fit),
    True.intro⟩

theorem seat96_1529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-3,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1530 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,10,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1535 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1536 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1557 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1565 fit),
    True.intro⟩

theorem seat96_1566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1581 fit),
    True.intro⟩

theorem seat96_1877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,8⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1463 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1878 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1881 fit),
    True.intro⟩

theorem seat96_1872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,2)) (children:=[(-1,3),(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1632 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1873 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1875 fit),
    True.intro⟩

theorem seat96_1990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2012 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2013 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2015 fit),
    True.intro⟩

theorem seat96_2020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2021 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2022 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2026 fit),
    True.intro⟩

theorem seat96_2035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2023 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2024 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2026 fit),
    True.intro⟩

theorem seat96_2018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,10,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,2)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1632 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1873 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1603 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1635 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1639 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2019 fit),
    True.intro⟩

theorem seat96_2044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,9⟩) :
    Win n 14 (tr a (0,8)) (tr a (4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1153 fit),
    True.intro⟩

theorem seat96_2045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-1,8)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,1)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2046 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2059 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2065 fit),
    True.intro⟩

theorem seat96_2066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,3),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2067 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2077 fit),
    True.intro⟩

theorem seat96_2108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,2)) (children:=[(-1,3),(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1632 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1873 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1875 fit),
    True.intro⟩

#print axioms seat96_2108

end OMA.S_oeis_a225551.SolUpper96
