import U92Receivers
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0801
import U93Rows0802

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_1569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,12⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1219 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1218 fit),
    True.intro⟩

theorem seat93_1580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1080 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1083 fit),
    True.intro⟩

theorem seat93_1581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_1582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-1,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1092 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1112 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1116 fit),
    True.intro⟩

theorem seat93_1590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,11⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1129 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1130 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1588 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1589 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1127 fit),
    True.intro⟩

theorem seat93_1591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,11⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1129 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1130 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1127 fit),
    True.intro⟩

theorem seat93_1592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_996 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1004 fit),
    True.intro⟩

theorem seat93_1595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 9 (tr a (-1,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1217 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1219 fit),
    True.intro⟩

theorem seat93_1601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-1,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1059 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1072 fit),
    True.intro⟩

theorem seat93_1602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-2,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1233 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1234 fit),
    True.intro⟩

theorem seat93_1622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1616 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1621 fit),
    True.intro⟩

theorem seat93_1632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1621 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1625 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1627 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1628 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1631 fit),
    True.intro⟩

theorem seat93_1634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1621 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1633 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1628 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1631 fit),
    True.intro⟩

theorem seat93_1682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 9 (tr a (0,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1217 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1219 fit),
    True.intro⟩

theorem seat93_1697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-2,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1092 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1112 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1116 fit),
    True.intro⟩

theorem seat93_1703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1016 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1008 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1026 fit),
    True.intro⟩

theorem seat93_1704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_1740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-2,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1739 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1196 fit),
    True.intro⟩

theorem seat93_1753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 9 (tr a (-2,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1741 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1752 fit),
    True.intro⟩

theorem seat93_1755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-4,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1191 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1752 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1754 fit),
    True.intro⟩

theorem seat93_1778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 9 (tr a (-1,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1776 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1777 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1132 fit),
    True.intro⟩

theorem seat93_1779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-3,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1134 fit),
    True.intro⟩

theorem seat93_1781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 9 (tr a (0,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1776 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1777 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1132 fit),
    True.intro⟩

theorem seat93_1784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 9 (tr a (0,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1273 fit),
    True.intro⟩

theorem seat93_1794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 9 (tr a (-3,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1792 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_767 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_768 fit),
    True.intro⟩

theorem seat93_1795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 9 (tr a (-3,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_767 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_768 fit),
    True.intro⟩

theorem seat93_1799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-4,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1176 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1182 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1185 fit),
    True.intro⟩

theorem seat93_1807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 9 (tr a (-5,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1793 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_768 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1806 fit),
    True.intro⟩

theorem seat93_1817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 9 (tr a (-4,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1192 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1202 fit),
    True.intro⟩

theorem seat93_1823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-5,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1822 fit),
    True.intro⟩

theorem seat93_1837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    True.intro⟩

theorem seat93_1840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1839 fit),
    True.intro⟩

theorem seat93_1841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,13⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1132 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1777 fit),
    True.intro⟩

theorem seat93_1842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 9 (tr a (-1,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1080 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1083 fit),
    True.intro⟩

theorem seat93_1845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_1851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1848 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1238 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1273 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1849 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    True.intro⟩

theorem seat93_1852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1238 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1273 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    True.intro⟩

theorem seat93_1856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_1861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-5,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_1871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1588 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1128 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1161 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1870 fit),
    True.intro⟩

theorem seat93_1872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1128 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1161 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1870 fit),
    True.intro⟩

theorem seat93_1880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-3,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1739 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1196 fit),
    True.intro⟩

theorem seat93_1881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-5,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1198 fit),
    True.intro⟩

theorem seat93_1906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-3,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1233 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1234 fit),
    True.intro⟩

theorem seat93_1913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 9 (tr a (-3,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_97 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_126 fit),
    True.intro⟩

theorem seat93_1915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-3,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1233 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1243 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1245 fit),
    True.intro⟩

theorem seat93_1916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-4,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1289 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1293 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1294 fit),
    True.intro⟩

theorem seat93_1928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-3,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1927 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1293 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1318 fit),
    True.intro⟩

theorem seat93_1932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-3,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1931 fit),
    True.intro⟩

theorem seat93_1934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-5,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1316 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1931 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1933 fit),
    True.intro⟩

theorem seat93_1950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-4,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    True.intro⟩

theorem seat93_1972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-4,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1970 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1971 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1821 fit),
    True.intro⟩

theorem seat93_1973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-5,7)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1405 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1407 fit),
    True.intro⟩

theorem seat93_1976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-6,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1975 fit),
    True.intro⟩

theorem seat93_1977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-6,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1822 fit),
    True.intro⟩

theorem seat93_1990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-2,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1988 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1233 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1243 fit),
    True.intro⟩

theorem seat93_1991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-4,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1233 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1243 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1245 fit),
    True.intro⟩

theorem seat93_1993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1988 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1233 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1243 fit),
    True.intro⟩

theorem seat93_1994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 9 (tr a (-1,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1273 fit),
    True.intro⟩

theorem seat93_2005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-5,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1289 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1293 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1294 fit),
    True.intro⟩

theorem seat93_2018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 9 (tr a (-5,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_354 fit),
    True.intro⟩

theorem seat93_2020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-5,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1320 fit),
    True.intro⟩

theorem seat93_2031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-6,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2021 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2028 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2030 fit),
    True.intro⟩

theorem seat93_2036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 9 (tr a (-5,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_826 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_834 fit),
    True.intro⟩

theorem seat93_2043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-6,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2037 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2042 fit),
    True.intro⟩

theorem seat93_2051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-5,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_2056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-7,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2055 fit),
    True.intro⟩

theorem seat93_2062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-5,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    True.intro⟩

theorem seat93_2064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-7,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1975 fit),
    True.intro⟩

theorem seat93_2070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-6,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1405 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1407 fit),
    True.intro⟩

theorem seat93_2085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-8,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2081 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1822 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2084 fit),
    True.intro⟩

theorem seat93_2096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 9 (tr a (-6,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_796 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_802 fit),
    True.intro⟩

theorem seat93_2105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-5,7)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2104 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_868 fit),
    True.intro⟩

theorem seat93_2106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,10⟩) :
    Win n 9 (tr a (-7,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_865 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_872 fit),
    True.intro⟩

theorem seat93_2119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2113 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2118 fit),
    True.intro⟩

theorem seat93_2123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 9 (tr a (-5,6)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1822 fit),
    True.intro⟩

theorem seat93_2124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 9 (tr a (-5,6)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_796 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_802 fit),
    True.intro⟩

theorem seat93_2125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-6,6)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_865 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_872 fit),
    True.intro⟩

theorem seat93_2131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 9 (tr a (-7,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2126 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2130 fit),
    True.intro⟩

theorem seat93_2137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2136 fit),
    True.intro⟩

theorem seat93_2142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 9 (tr a (-8,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2138 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2130 fit),
    True.intro⟩

theorem seat93_2150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-7,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2055 fit),
    True.intro⟩

theorem seat93_2157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-8,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2156 fit),
    True.intro⟩

theorem seat93_2176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 9 (tr a (-10,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2175 fit),
    True.intro⟩

theorem seat93_2187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-6,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1975 fit),
    True.intro⟩

theorem seat93_2191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_802 fit),
    True.intro⟩

theorem seat93_2200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 9 (tr a (-8,7)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2199 fit),
    True.intro⟩

theorem seat93_2203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-6,7)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1975 fit),
    True.intro⟩

theorem seat93_2246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1009 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1010 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1019 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1026 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2241 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2242 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2245 fit),
    True.intro⟩

theorem seat93_2247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1010 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2242 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2245 fit),
    True.intro⟩

theorem seat93_2318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-4,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_85 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_87 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1443 fit),
    True.intro⟩

theorem seat93_2320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 9 (tr a (-4,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_85 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_87 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1443 fit),
    True.intro⟩

theorem seat93_2322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-5,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_888 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_906 fit),
    True.intro⟩

theorem seat93_2327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-6,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2126 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2130 fit),
    True.intro⟩

theorem seat93_2353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 9 (tr a (-8,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2331 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2352 fit),
    True.intro⟩

theorem seat93_2367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 9 (tr a (-5,4)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_26 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2366 fit),
    True.intro⟩

theorem seat93_2385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2369 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2384 fit),
    True.intro⟩

theorem seat93_2394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-7,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2391 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2393 fit),
    True.intro⟩

theorem seat93_2399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2395 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2396 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2398 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2384 fit),
    True.intro⟩

theorem seat93_2411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-6,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2126 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2130 fit),
    True.intro⟩

theorem seat93_2412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-7,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_957 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_967 fit),
    True.intro⟩

theorem seat93_2429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 9 (tr a (-7,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2413 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2415 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2428 fit),
    True.intro⟩

theorem seat93_2433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,5⟩) :
    Win n 9 (tr a (-9,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2432 fit),
    True.intro⟩

theorem seat93_2452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 9 (tr a (-8,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2431 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2446 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2451 fit),
    True.intro⟩

theorem seat93_2455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-5,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2454 fit),
    True.intro⟩

theorem seat93_2458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-4,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1649 fit),
    True.intro⟩

theorem seat93_2467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 9 (tr a (-5,2)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2461 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2466 fit),
    True.intro⟩

theorem seat93_2480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-7,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2391 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2393 fit),
    True.intro⟩

theorem seat93_2502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,3)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2485 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2501 fit),
    True.intro⟩

theorem seat93_2506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,4⟩) :
    Win n 9 (tr a (-9,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2505 fit),
    True.intro⟩

theorem seat93_2508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 9 (tr a (-6,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2369 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2384 fit),
    True.intro⟩

theorem seat93_2524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2504 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2523 fit),
    True.intro⟩

theorem seat93_2533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,4⟩) :
    Win n 9 (tr a (-5,2)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2532 fit),
    True.intro⟩

theorem seat93_2561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2535 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2560 fit),
    True.intro⟩

theorem seat93_2570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2569 fit),
    True.intro⟩

theorem seat93_2575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2571 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2572 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2560 fit),
    True.intro⟩

theorem seat93_2586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 9 (tr a (-7,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2579 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2585 fit),
    True.intro⟩

theorem seat93_2588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 9 (tr a (-8,3)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2505 fit),
    True.intro⟩

theorem seat93_2630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-7,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2628 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1933 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2629 fit),
    True.intro⟩

theorem seat93_2645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 9 (tr a (-6,7)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1975 fit),
    True.intro⟩

theorem seat93_2647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-8,7)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2136 fit),
    True.intro⟩

theorem seat93_2653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 9 (tr a (-7,7)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2651 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2133 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2652 fit),
    True.intro⟩

theorem seat93_2654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 9 (tr a (-9,7)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2175 fit),
    True.intro⟩

theorem seat93_2656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,6)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2136 fit),
    True.intro⟩

theorem seat93_2660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-7,6)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,5)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2657 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2658 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2659 fit),
    True.intro⟩

theorem seat93_2663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,8⟩) :
    Win n 9 (tr a (-9,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2662 fit),
    True.intro⟩

theorem seat93_2680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 9 (tr a (-7,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2021 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2028 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2030 fit),
    True.intro⟩

theorem seat93_2682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 9 (tr a (-9,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2681 fit),
    True.intro⟩

theorem seat93_2691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,10⟩) :
    Win n 9 (tr a (-8,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2687 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2690 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_837 fit),
    True.intro⟩

theorem seat93_2699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2037 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2042 fit),
    True.intro⟩

#print axioms seat93_2699

end OMA.S_oeis_a225551.SolUpper93
