import U92Plan01
import U92Plan02
import U92Plan04
import U92Plan05
import U93Rows1100
import U93Rows1200
import U94Feet1100
import U94Finish
import U95Root
import U96Foot1000
import U96Foot1001
import U96Foot1002
import U96Foot1100
import U96Foot1101
import U96Foot1200
import U96Foot1201

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_1681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1678 fit),
    True.intro⟩

theorem seat96_1149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1040 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1152 fit),
    True.intro⟩

theorem seat96_1153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-3,3)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1040 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat94_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1152 fit),
    True.intro⟩

theorem seat96_1224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(1,7)) (t:=(2,0)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1192 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1225 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1230 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1232 fit),
    True.intro⟩

theorem seat96_1234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,0)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1235 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1236 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1239 fit),
    True.intro⟩

theorem seat96_1241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (1,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(1,0)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1193 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1231 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1220 fit),
    True.intro⟩

theorem seat96_514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-3,6)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_515 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_266 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_554 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_673 fit),
    True.intro⟩

theorem seat96_910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,7⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_913 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_914 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_950 fit),
    True.intro⟩

theorem seat96_1005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 13 (tr a (-3,7)) (tr a (-5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1027 fit),
    True.intro⟩

theorem seat96_678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(3,8)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_679 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_788 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    True.intro⟩

theorem seat96_1054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(2,8)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_791 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1056 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat96_1081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat96_803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1605 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_882 fit),
    True.intro⟩

theorem seat96_2028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,1)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2029 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2032 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2034 fit),
    True.intro⟩

theorem seat96_2023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,9,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1498 fit),
    True.intro⟩

theorem seat96_2026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(1,1)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2027 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_806 fit),
    True.intro⟩

theorem seat96_1873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,2)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1155 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1874 fit),
    True.intro⟩

theorem seat96_1875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(1,2)) (children:=[(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1038 fit),
    True.intro⟩

theorem seat96_1459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(-3,6)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1043 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_912 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1460 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_913 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1461 fit),
    True.intro⟩

theorem seat96_1049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_901 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_909 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1052 fit),
    True.intro⟩

theorem seat96_2114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(-4,1)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1502 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1510 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1520 fit),
    True.intro⟩

theorem seat96_2115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-4,1)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1264 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,9,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1522 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1523 fit),
    True.intro⟩

theorem seat96_2025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,1)) (children:=[(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1833 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1964 fit),
    True.intro⟩

theorem seat96_1997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,0)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2000 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2011 fit),
    True.intro⟩

theorem seat96_2012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,0)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1235 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1236 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1239 fit),
    True.intro⟩

theorem seat96_2015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(1,0)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1237 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1238 fit),
    True.intro⟩

theorem seat96_2041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(1,2)) (children:=[(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1864 fit),
    True.intro⟩

theorem seat96_2043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-2,2)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1038 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1155 fit),
    True.intro⟩

theorem seat96_2078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(3,8)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2079 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2080 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2106 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2107 fit),
    True.intro⟩

theorem seat96_1416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1398 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1401 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1397 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1396 fit),
    True.intro⟩

theorem seat96_1417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1398 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1401 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1396 fit),
    True.intro⟩

theorem seat96_1418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1151 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat94_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1040 fit),
    True.intro⟩

theorem seat96_1419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat94_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1412 fit),
    True.intro⟩

theorem seat96_1738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 13 (tr a (-3,7)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1027 fit),
    True.intro⟩

theorem seat96_1107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1109 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_82 fit),
    True.intro⟩

theorem seat96_1463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(1,7)) (t:=(2,1)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1464 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1481 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1482 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1483 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1484 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1485 fit),
    True.intro⟩

theorem seat96_1486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,9,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1498 fit),
    True.intro⟩

theorem seat96_1509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(-4,1)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1502 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1510 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1520 fit),
    True.intro⟩

theorem seat96_1521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-4,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-4,1)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1264 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,9,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1522 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1523 fit),
    True.intro⟩

theorem seat96_1394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1395 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1396 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1397 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1401 fit),
    True.intro⟩

theorem seat96_1421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(4,3)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1395 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1396 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1401 fit),
    True.intro⟩

theorem seat96_1422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat96_1405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1407 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1409 fit),
    True.intro⟩

theorem seat96_1411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat94_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1412 fit),
    True.intro⟩

theorem seat96_1425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(3,7)) (children:=[(-1,4),(-1,5),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1426 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1438 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    True.intro⟩

theorem seat96_1590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1151 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat94_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1040 fit),
    True.intro⟩

theorem seat96_1592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_913 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1461 fit),
    True.intro⟩

theorem seat96_1596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,9⟩) :
    Win n 13 (tr a (-1,8)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(1,9)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1597 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1548 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1599 fit),
    True.intro⟩

theorem seat96_1674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-1,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat96_1675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1678 fit),
    True.intro⟩

theorem seat96_1685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-1,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1573 fit),
    True.intro⟩

theorem seat96_1687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-4,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat96_1691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 13 (tr a (-3,7)) (tr a (-5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1693 fit),
    True.intro⟩

theorem seat96_1695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,8)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1697 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1698 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_581 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1701 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1721 fit),
    True.intro⟩

theorem seat96_1726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1558 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1561 fit),
    True.intro⟩

theorem seat96_1727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1698 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1728 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1700 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1721 fit),
    True.intro⟩

theorem seat96_1732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_0 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_0 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat96_1743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1744 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_507 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1746 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat96_1758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(4,7)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1759 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1761 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1764 fit),
    True.intro⟩

theorem seat96_1765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(4,7)) (children:=[(-1,4),(-1,5),(0,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1091 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1093 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_76 fit),
    True.intro⟩

theorem seat96_1771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(4,7)) (children:=[(-1,5),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1761 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    True.intro⟩

theorem seat96_1774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1764 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1777 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1824 fit),
    True.intro⟩

theorem seat96_1827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1558 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1561 fit),
    True.intro⟩

theorem seat96_1617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1618 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1627 fit),
    True.intro⟩

theorem seat96_1628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,2)) (children:=[(-1,3),(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1629 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1630 fit),
    True.intro⟩

theorem seat96_1635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(-4,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1636 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1615 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1605 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1637 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1638 fit),
    True.intro⟩

theorem seat96_1639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-4,2)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1621 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1640 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1618 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1620 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1641 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1653 fit),
    True.intro⟩

theorem seat96_1655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-4,8)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1656 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1658 fit),
    True.intro⟩

theorem seat96_1444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat96_1528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1151 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1040 fit),
    True.intro⟩

theorem seat96_1530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-2,1)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1512 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1532 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1534 fit),
    True.intro⟩

theorem seat96_1535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,10,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-2,1)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_806 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1498 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,9,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1487 fit),
    True.intro⟩

#print axioms seat96_1535

end OMA.S_oeis_a225551.SolUpper96
