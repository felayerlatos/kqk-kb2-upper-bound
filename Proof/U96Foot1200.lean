import U91Graph07
import U92Plan02
import U92Plan03
import U92Plan04
import U93Rows1000
import U93Rows1100
import U94Finish
import U95Root
import U96Foot1000
import U96Foot1001
import U96Foot1100
import U96Foot1101

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_2136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 12 (tr a (-5,7)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1143 fit),
    True.intro⟩

theorem seat96_1676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-1,3)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1070 fit),
    True.intro⟩

theorem seat96_1677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1004 fit),
    True.intro⟩

theorem seat96_1678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1524 fit),
    True.intro⟩

theorem seat96_1151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_605 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_649 fit),
    True.intro⟩

theorem seat96_1152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_1154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1070 fit),
    True.intro⟩

theorem seat96_1161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (2,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(2,0)) (children:=[(-1,2),(-1,4),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1162 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1192 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1220 fit),
    True.intro⟩

theorem seat96_1225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-3,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1226 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1229 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1266 fit),
    True.intro⟩

theorem seat96_1231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-2,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_1232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (1,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-4,5)) (children:=[(-1,4),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1233 fit),
    True.intro⟩

theorem seat96_1239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_1240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1230 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1193 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1220 fit),
    True.intro⟩

theorem seat96_1079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 12 (tr a (0,7)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_828 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1080 fit),
    True.intro⟩

theorem seat96_1086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1050 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1052 fit),
    True.intro⟩

theorem seat96_554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_605 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_649 fit),
    True.intro⟩

theorem seat96_673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_675 fit),
    True.intro⟩

theorem seat96_1669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1670 fit),
    True.intro⟩

theorem seat96_909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_605 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_649 fit),
    True.intro⟩

theorem seat96_912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_675 fit),
    True.intro⟩

theorem seat96_913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_872 fit),
    True.intro⟩

theorem seat96_914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_943 fit),
    True.intro⟩

theorem seat96_950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_953 fit),
    True.intro⟩

theorem seat96_1001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1004 fit),
    True.intro⟩

theorem seat96_1006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_790 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1007 fit),
    True.intro⟩

theorem seat96_1014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_1015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_943 fit),
    True.intro⟩

theorem seat96_1016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1017 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1019 fit),
    True.intro⟩

theorem seat96_1027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (-5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat96_679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-1,5)) (children:=[(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_754 fit),
    True.intro⟩

theorem seat96_788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 12 (tr a (0,7)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_680 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_790 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_790 fit),
    True.intro⟩

theorem seat96_804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(0,1)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_810 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_811 fit),
    True.intro⟩

theorem seat96_827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_872 fit),
    True.intro⟩

theorem seat96_882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_2030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (3,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_2031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_2033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1004 fit),
    True.intro⟩

theorem seat96_2034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1524 fit),
    True.intro⟩

theorem seat96_1487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,9,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-3,1)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1492 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    True.intro⟩

theorem seat96_1498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_2024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,1)) (children:=[(-1,2),(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1500 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1879 fit),
    True.intro⟩

theorem seat96_2027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-2,5)) (children:=[(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_829 fit),
    True.intro⟩

theorem seat96_1632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1633 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1155 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1038 fit),
    True.intro⟩

theorem seat96_1874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat96_1876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (2,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    True.intro⟩

theorem seat96_1657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_915 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_922 fit),
    True.intro⟩

theorem seat96_1042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1043 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_263 fit),
    True.intro⟩

theorem seat96_1461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_1082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1084 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1085 fit),
    True.intro⟩

theorem seat96_1511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-5,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1512 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1518 fit),
    True.intro⟩

theorem seat96_1520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-5,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1084 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1085 fit),
    True.intro⟩

theorem seat96_1268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1313 fit),
    True.intro⟩

theorem seat96_1522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-5,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1138 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_218 fit),
    True.intro⟩

theorem seat96_1523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-5,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1524 fit),
    True.intro⟩

theorem seat96_2021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1503 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1506 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1500 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    True.intro⟩

theorem seat96_2022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1492 fit),
    True.intro⟩

theorem seat96_1964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_213 fit),
    True.intro⟩

theorem seat96_1991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(2,0)) (children:=[(-1,2),(-1,4),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1992 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1993 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1994 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1995 fit),
    True.intro⟩

theorem seat96_1999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (3,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_464 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_712 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1155 fit),
    True.intro⟩

theorem seat96_2001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (2,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_2010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_943 fit),
    True.intro⟩

theorem seat96_2011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1524 fit),
    True.intro⟩

theorem seat96_2013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2014 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1995 fit),
    True.intro⟩

theorem seat96_2016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (2,0)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-3,5)) (children:=[(-1,4),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_498 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1092 fit),
    True.intro⟩

theorem seat96_1137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1138 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_218 fit),
    True.intro⟩

theorem seat96_1859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-2,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_675 fit),
    True.intro⟩

theorem seat96_2042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-2,2)) (children:=[(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1633 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1155 fit),
    True.intro⟩

theorem seat96_2080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_2081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (-3,7)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_648 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2083 fit),
    True.intro⟩

theorem seat96_2107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-4,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

#print axioms seat96_2107

end OMA.S_oeis_a225551.SolUpper96
