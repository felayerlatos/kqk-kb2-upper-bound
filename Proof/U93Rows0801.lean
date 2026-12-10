import U92Receivers
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_1387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-4,6)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_743 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_825 fit),
    True.intro⟩

theorem seat93_1389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 8 (tr a (-3,5)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_32 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_34 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_36 fit),
    True.intro⟩

theorem seat93_1390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 8 (tr a (-3,5)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_83 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_84 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_283 fit),
    True.intro⟩

theorem seat93_1405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 8 (tr a (-4,7)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1403 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_863 fit),
    True.intro⟩

theorem seat93_1407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-6,7)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_864 fit),
    True.intro⟩

theorem seat93_1410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 8 (tr a (-2,6)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_684 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_687 fit),
    True.intro⟩

theorem seat93_1411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-4,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_743 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_825 fit),
    True.intro⟩

theorem seat93_1416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 8 (tr a (-5,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1966 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1415 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_283 fit),
    True.intro⟩

theorem seat93_1493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-3,9)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1478 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1479 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1490 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1491 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1492 fit),
    True.intro⟩

theorem seat93_1496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_58 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_59 fit),
    True.intro⟩

theorem seat93_1502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,1)) (children:=[(-1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_196 fit),
    True.intro⟩

theorem seat93_1505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_1511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(3,9)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1491 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1490 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1478 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1479 fit),
    True.intro⟩

theorem seat93_1525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (4,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_1550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_1567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_1571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_1575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1574 fit),
    True.intro⟩

theorem seat93_1594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_1597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_1621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1618 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1619 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1620 fit),
    True.intro⟩

theorem seat93_1625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1619 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1624 fit),
    True.intro⟩

theorem seat93_1628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    True.intro⟩

theorem seat93_1631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1629 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1630 fit),
    True.intro⟩

theorem seat93_1633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1020 fit),
    True.intro⟩

theorem seat93_1677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1079 fit),
    True.intro⟩

theorem seat93_1681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_1683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_1696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_1699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_1739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (-1,7)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1720 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1738 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1189 fit),
    True.intro⟩

theorem seat93_1741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (0,6)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1720 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1738 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1189 fit),
    True.intro⟩

theorem seat93_1745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,12⟩) :
    Win n 8 (tr a (0,6)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1742 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1743 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1314 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1744 fit),
    True.intro⟩

theorem seat93_1752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 8 (tr a (-2,6)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1124 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    True.intro⟩

theorem seat93_1774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1772 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1773 fit),
    True.intro⟩

theorem seat93_1776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1775 fit),
    True.intro⟩

theorem seat93_1777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1179 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1189 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1720 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1738 fit),
    True.intro⟩

theorem seat93_1782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_995 fit),
    True.intro⟩

theorem seat93_1783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,12⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1314 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1744 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1742 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1743 fit),
    True.intro⟩

theorem seat93_1792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 8 (tr a (-1,6)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1064 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1115 fit),
    True.intro⟩

theorem seat93_1793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-3,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1181 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1184 fit),
    True.intro⟩

theorem seat93_1798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_1801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-6,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_1806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 8 (tr a (-4,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1804 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1805 fit),
    True.intro⟩

theorem seat93_1818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 8 (tr a (-4,6)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1804 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1805 fit),
    True.intro⟩

theorem seat93_1821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 8 (tr a (-4,6)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1819 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1820 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_806 fit),
    True.intro⟩

theorem seat93_1822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,9⟩) :
    Win n 8 (tr a (-6,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_841 fit),
    True.intro⟩

theorem seat93_1836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (0,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1835 fit),
    True.intro⟩

theorem seat93_1839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_1844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-2,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1772 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1773 fit),
    True.intro⟩

theorem seat93_1860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-4,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1859 fit),
    True.intro⟩

theorem seat93_1867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1020 fit),
    True.intro⟩

theorem seat93_1870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1124 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1869 fit),
    True.intro⟩

theorem seat93_1879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1859 fit),
    True.intro⟩

theorem seat93_1897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 8 (tr a (-6,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1893 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1896 fit),
    True.intro⟩

theorem seat93_1905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_1908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_1927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 8 (tr a (-2,7)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1925 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1926 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_742 fit),
    True.intro⟩

theorem seat93_1929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 8 (tr a (-1,6)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1925 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1926 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_742 fit),
    True.intro⟩

theorem seat93_1930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,12⟩) :
    Win n 8 (tr a (-1,6)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1742 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1743 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1314 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1744 fit),
    True.intro⟩

theorem seat93_1931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 8 (tr a (-3,6)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1744 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_783 fit),
    True.intro⟩

theorem seat93_1933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,9⟩) :
    Win n 8 (tr a (-5,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_784 fit),
    True.intro⟩

theorem seat93_1948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 8 (tr a (-3,7)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1946 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1947 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1804 fit),
    True.intro⟩

theorem seat93_1949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 8 (tr a (-5,7)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1804 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1805 fit),
    True.intro⟩

theorem seat93_1951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 8 (tr a (-2,6)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1946 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1947 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1804 fit),
    True.intro⟩

theorem seat93_1970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (-2,6)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1952 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1968 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1819 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1820 fit),
    True.intro⟩

theorem seat93_1971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 8 (tr a (-3,6)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1403 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_863 fit),
    True.intro⟩

theorem seat93_1975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 8 (tr a (-7,7)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1974 fit),
    True.intro⟩

theorem seat93_1987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1986 fit),
    True.intro⟩

theorem seat93_1989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (0,7)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1720 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1738 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1189 fit),
    True.intro⟩

theorem seat93_2004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_2011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-7,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_2028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 8 (tr a (-5,7)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-4,6)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2022 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_849 fit),
    True.intro⟩

theorem seat93_2030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-7,7)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_852 fit),
    True.intro⟩

theorem seat93_2037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 8 (tr a (-5,6)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1893 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1896 fit),
    True.intro⟩

theorem seat93_2041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 8 (tr a (-5,6)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2038 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_902 fit),
    True.intro⟩

theorem seat93_2042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 8 (tr a (-7,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_905 fit),
    True.intro⟩

theorem seat93_2055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-6,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2054 fit),
    True.intro⟩

theorem seat93_2061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2054 fit),
    True.intro⟩

theorem seat93_2063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-6,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_2075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-8,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_2084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-7,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2083 fit),
    True.intro⟩

theorem seat93_2104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 8 (tr a (-3,6)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1969 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2103 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1819 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_867 fit),
    True.intro⟩

theorem seat93_2113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-5,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_864 fit),
    True.intro⟩

theorem seat93_2114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 8 (tr a (-5,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_61 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_62 fit),
    True.intro⟩

theorem seat93_2118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 8 (tr a (-6,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_62 fit),
    True.intro⟩

theorem seat93_2126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 8 (tr a (-5,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_841 fit),
    True.intro⟩

theorem seat93_2129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 8 (tr a (-5,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2127 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2128 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_26 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_22 fit),
    True.intro⟩

theorem seat93_2130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 8 (tr a (-7,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_21 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_22 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_616 fit),
    True.intro⟩

theorem seat93_2134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-6,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_852 fit),
    True.intro⟩

theorem seat93_2136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_2139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 8 (tr a (-6,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_964 fit),
    True.intro⟩

theorem seat93_2141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 8 (tr a (-7,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_21 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_616 fit),
    True.intro⟩

theorem seat93_2156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-7,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2155 fit),
    True.intro⟩

theorem seat93_2170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-8,8)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_2171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-8,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_2175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 8 (tr a (-8,7)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_2190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 8 (tr a (-6,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2189 fit),
    True.intro⟩

theorem seat93_2197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 8 (tr a (-7,7)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1974 fit),
    True.intro⟩

theorem seat93_2198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 8 (tr a (-7,7)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1974 fit),
    True.intro⟩

theorem seat93_2199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 8 (tr a (-9,7)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_2204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 8 (tr a (-8,7)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_2239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-3,7)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,7)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2238 fit),
    True.intro⟩

theorem seat93_2242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    True.intro⟩

theorem seat93_2245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1012 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1013 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2243 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2244 fit),
    True.intro⟩

theorem seat93_2329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 8 (tr a (-6,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_964 fit),
    True.intro⟩

theorem seat93_2330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 8 (tr a (-6,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_905 fit),
    True.intro⟩

theorem seat93_2348 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,4⟩) :
    Win n 8 (tr a (-6,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2347 fit),
    True.intro⟩

theorem seat93_2352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 8 (tr a (-7,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2351 fit),
    True.intro⟩

theorem seat93_2355 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,4⟩) :
    Win n 8 (tr a (-5,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2448 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1513 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1516 fit),
    True.intro⟩

theorem seat93_2366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-6,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2365 fit),
    True.intro⟩

theorem seat93_2368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-6,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2365 fit),
    True.intro⟩

theorem seat93_2369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,4⟩) :
    Win n 8 (tr a (-5,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2347 fit),
    True.intro⟩

theorem seat93_2374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 8 (tr a (-5,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,2)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2370 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2371 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2372 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2373 fit),
    True.intro⟩

theorem seat93_2384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2381 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2373 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2383 fit),
    True.intro⟩

theorem seat93_2391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-6,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2388 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2390 fit),
    True.intro⟩

theorem seat93_2393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2392 fit),
    True.intro⟩

theorem seat93_2398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2383 fit),
    True.intro⟩

theorem seat93_2414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 8 (tr a (-5,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_20 fit),
    True.intro⟩

theorem seat93_2428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2416 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2427 fit),
    True.intro⟩

theorem seat93_2432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2427 fit),
    True.intro⟩

theorem seat93_2437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-6,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2365 fit),
    True.intro⟩

theorem seat93_2446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 8 (tr a (-6,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2438 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2445 fit),
    True.intro⟩

theorem seat93_2451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 8 (tr a (-7,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2447 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2450 fit),
    True.intro⟩

theorem seat93_2454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 8 (tr a (-6,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2416 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2427 fit),
    True.intro⟩

theorem seat93_2457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 8 (tr a (-3,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,3)) (t:=(3,5)) (children:=[(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_206 fit),
    True.intro⟩

theorem seat93_2460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-5,2)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2438 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2445 fit),
    True.intro⟩

theorem seat93_2462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 8 (tr a (-3,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,3)) (t:=(3,5)) (children:=[(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_206 fit),
    True.intro⟩

theorem seat93_2466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 8 (tr a (-5,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,2)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2463 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2464 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2465 fit),
    True.intro⟩

theorem seat93_2468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 8 (tr a (-6,2)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2381 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2373 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2383 fit),
    True.intro⟩

#print axioms seat93_2468

end OMA.S_oeis_a225551.SolUpper93
