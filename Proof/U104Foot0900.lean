import U104Foot0600
import U104Foot0700
import U104Foot0701
import U104Foot0800
import U91Graph14
import U91HighGraph12
import U91HighGraph22
import U91HighGraph24
import U92Plan01
import U92Plan02
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U94Finish
import U95Root
import U96Foot0700
import U96Foot0800
import U96Foot0801
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_1422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1423 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1424 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1427 fit),
    True.intro⟩

theorem seat104_1429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1075 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_933 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1754 fit),
    True.intro⟩

theorem seat104_1304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1305 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1306 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1310 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1057 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_933 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_940 fit),
    True.intro⟩

theorem seat104_1319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1320 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1321 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_567 fit),
    True.intro⟩

theorem seat104_1056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1057 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1075 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_940 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1754 fit),
    True.intro⟩

theorem seat104_1323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_933 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_940 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_942 fit),
    True.intro⟩

theorem seat104_947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-4,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-5,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_1234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1235 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1276 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1274 fit),
    True.intro⟩

theorem seat104_1251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_814 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1007 fit),
    True.intro⟩

theorem seat104_1162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2628 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1790 fit),
    True.intro⟩

theorem seat104_1168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1790 fit),
    True.intro⟩

theorem seat104_1189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_1190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_1113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1115 fit),
    True.intro⟩

theorem seat104_1132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,5)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1089 fit),
    True.intro⟩

theorem seat104_1135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_1136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_1083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,5)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1089 fit),
    True.intro⟩

theorem seat104_1098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_672 fit),
    True.intro⟩

theorem seat104_1100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_672 fit),
    True.intro⟩

theorem seat104_938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 9 (tr a (-4,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_665 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_666 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_345 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_348 fit),
    True.intro⟩

theorem seat104_955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 9 (tr a (-4,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_666 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_345 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_348 fit),
    True.intro⟩

theorem seat104_956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-6,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(1,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_269 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_503 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_501 fit),
    True.intro⟩

theorem seat104_453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_454 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_456 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    True.intro⟩

theorem seat104_457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_2447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    True.intro⟩

theorem seat104_1887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,8)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_166 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1297 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_197 fit),
    True.intro⟩

theorem seat104_2448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_814 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1007 fit),
    True.intro⟩

theorem seat104_2450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_160 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_602 fit),
    True.intro⟩

theorem seat104_1838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    True.intro⟩

theorem seat104_1764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_933 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_940 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_942 fit),
    True.intro⟩

theorem seat104_1492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_834 fit),
    True.intro⟩

theorem seat104_1116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_678 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_354 fit),
    True.intro⟩

theorem seat104_470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_164 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_472 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_473 fit),
    True.intro⟩

theorem seat104_477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_471 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_491 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_472 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_492 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_497 fit),
    True.intro⟩

theorem seat104_535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_536 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_540 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_548 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_549 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_552 fit),
    True.intro⟩

theorem seat104_559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_768 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_444 fit),
    True.intro⟩

theorem seat104_573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_354 fit),
    True.intro⟩

theorem seat104_599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_160 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_602 fit),
    True.intro⟩

theorem seat104_603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_101 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_260 fit),
    True.intro⟩

theorem seat104_609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_97 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_600 fit),
    True.intro⟩

theorem seat104_780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_304 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_306 fit),
    True.intro⟩

theorem seat104_793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_786 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_787 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_306 fit),
    True.intro⟩

theorem seat104_622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_623 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_491 fit),
    True.intro⟩

theorem seat104_613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_618 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_600 fit),
    True.intro⟩

theorem seat104_1724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1726 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat104_1730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1726 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1727 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat104_919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_678 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_354 fit),
    True.intro⟩

theorem seat104_682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_672 fit),
    True.intro⟩

theorem seat104_688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_454 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_456 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    True.intro⟩

theorem seat104_882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    True.intro⟩

theorem seat104_1453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_698 fit),
    True.intro⟩

theorem seat104_1117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_1218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_1178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2463 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_726 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_722 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1443 fit),
    True.intro⟩

theorem seat104_1629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_1634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3216 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1637 fit),
    True.intro⟩

theorem seat104_1500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2766 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1486 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1488 fit),
    True.intro⟩

theorem seat104_1505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 9 (tr a (-6,5)) (tr a (-5,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,5)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1506 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_814 fit),
    True.intro⟩

theorem seat104_1533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_726 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1246 fit),
    True.intro⟩

theorem seat104_1225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-4,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1226 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1032 fit),
    True.intro⟩

#print axioms seat104_1225

end OMA.S_oeis_a225551.SolUpper104
