import U91HighGraph10
import U92Plan01
import U92Plan02
import U92Plan03
import U92Plan04
import U92Plan06
import U92Plan07
import U93Rows0900
import U93Rows0903
import U93Rows1000
import U93Rows1001
import U94Feet0800
import U94Feet0900
import U94Feet1000
import U94Finish
import U95Root
import U96Foot0801
import U96Foot0900
import U96Foot0901
import U96Foot1000
import U96Foot1001

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_2106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 11 (tr a (-4,7)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_825 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_949 fit),
    True.intro⟩

theorem seat96_1143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1145 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1146 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_382 fit),
    True.intro⟩

theorem seat96_1070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,3)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_512 fit),
    True.intro⟩

theorem seat96_754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_781 fit),
    True.intro⟩

theorem seat96_1002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1000 fit),
    True.intro⟩

theorem seat96_1003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_925 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1170 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_931 fit),
    True.intro⟩

theorem seat96_1004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_825 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_949 fit),
    True.intro⟩

theorem seat96_1139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_663 fit),
    True.intro⟩

theorem seat96_1524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_824 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_826 fit),
    True.intro⟩

theorem seat96_1040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_512 fit),
    True.intro⟩

theorem seat96_1150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat96_595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1142 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_556 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_596 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_597 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_601 fit),
    True.intro⟩

theorem seat96_605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_606 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_648 fit),
    True.intro⟩

theorem seat96_649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_663 fit),
    True.intro⟩

theorem seat96_511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_512 fit),
    True.intro⟩

theorem seat96_1162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-3,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(-3,0)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1169 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1170 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1178 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1191 fit),
    True.intro⟩

theorem seat96_1192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-3,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_663 fit),
    True.intro⟩

theorem seat96_1193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,0)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1194 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1197 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1206 fit),
    True.intro⟩

theorem seat96_1216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(1,6)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1169 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1217 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1218 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1219 fit),
    True.intro⟩

theorem seat96_1226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat96_1229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(4,6)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1127 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    True.intro⟩

theorem seat96_951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_663 fit),
    True.intro⟩

theorem seat96_1233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_793 fit),
    True.intro⟩

theorem seat96_1236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_498 fit),
    True.intro⟩

theorem seat96_1237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,0)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1197 fit),
    True.intro⟩

theorem seat96_828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_463 fit),
    True.intro⟩

theorem seat96_829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_34 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_832 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_57 fit),
    True.intro⟩

theorem seat96_1050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2745 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2 fit),
    True.intro⟩

theorem seat96_1051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_463 fit),
    True.intro⟩

theorem seat96_1052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat96_553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_463 fit),
    True.intro⟩

theorem seat96_901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-3,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_902 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_908 fit),
    True.intro⟩

theorem seat96_841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_21 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_844 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_866 fit),
    True.intro⟩

theorem seat96_867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_868 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_871 fit),
    True.intro⟩

theorem seat96_872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_873 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_878 fit),
    True.intro⟩

theorem seat96_915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_921 fit),
    True.intro⟩

theorem seat96_922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_34 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_832 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_57 fit),
    True.intro⟩

theorem seat96_923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_21 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_844 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_866 fit),
    True.intro⟩

theorem seat96_924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_925 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1170 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_931 fit),
    True.intro⟩

theorem seat96_943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_825 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_949 fit),
    True.intro⟩

theorem seat96_961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-5,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1000 fit),
    True.intro⟩

theorem seat96_790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_463 fit),
    True.intro⟩

theorem seat96_1007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1008 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1013 fit),
    True.intro⟩

theorem seat96_1028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_873 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_878 fit),
    True.intro⟩

theorem seat96_709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(-2,5)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_681 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_750 fit),
    True.intro⟩

theorem seat96_1055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(3,8)) (children:=[(-1,3),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_469 fit),
    True.intro⟩

theorem seat96_1056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_606 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_648 fit),
    True.intro⟩

theorem seat96_805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_463 fit),
    True.intro⟩

theorem seat96_806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,1)) (children:=[(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_807 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_808 fit),
    True.intro⟩

theorem seat96_811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_824 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_826 fit),
    True.intro⟩

theorem seat96_2029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1326 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1328 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1334 fit),
    True.intro⟩

theorem seat96_2032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1000 fit),
    True.intro⟩

theorem seat96_1488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,1)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_44 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_10 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1491 fit),
    True.intro⟩

theorem seat96_1492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_498 fit),
    True.intro⟩

theorem seat96_1493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-4,1)) (children:=[(-1,3),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1494 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1495 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1496 fit),
    True.intro⟩

theorem seat96_1497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,1)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_44 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_10 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1491 fit),
    True.intro⟩

theorem seat96_1879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(1,1)) (children:=[(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1880 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_10 fit),
    True.intro⟩

theorem seat96_1633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-3,2)) (children:=[(-1,3),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1156 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_17 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1159 fit),
    True.intro⟩

theorem seat96_1155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-3,2)) (children:=[(-1,3),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1156 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_48 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1159 fit),
    True.intro⟩

theorem seat96_1426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(4,7)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1427 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1437 fit),
    True.intro⟩

theorem seat96_1656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(3,8)) (children:=[(-1,3),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_469 fit),
    True.intro⟩

theorem seat96_1043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2745 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2 fit),
    True.intro⟩

theorem seat96_1044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat96_1460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_921 fit),
    True.intro⟩

theorem seat96_1084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_921 fit),
    True.intro⟩

theorem seat96_1085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat96_1510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1326 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1328 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1334 fit),
    True.intro⟩

theorem seat96_1503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(-4,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1266 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1248 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1504 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1505 fit),
    True.intro⟩

theorem seat96_1513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,2),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1514 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1467 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1468 fit),
    True.intro⟩

theorem seat96_1518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_868 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_871 fit),
    True.intro⟩

theorem seat96_1519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_921 fit),
    True.intro⟩

theorem seat96_1264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-3,1)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1247 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1265 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1253 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1267 fit),
    True.intro⟩

#print axioms seat96_1264

end OMA.S_oeis_a225551.SolUpper96
