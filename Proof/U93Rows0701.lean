import U92Receivers
import U93Rows0400
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_1403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,12⟩) :
    Win n 7 (tr a (-2,6)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_860 fit),
    True.intro⟩

theorem seat93_1406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 7 (tr a (-5,7)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_1478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1468 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1469 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1477 fit),
    True.intro⟩

theorem seat93_1479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat93_1490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1485 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1489 fit),
    True.intro⟩

theorem seat93_1491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_1492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat93_1495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1488 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1489 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1485 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1486 fit),
    True.intro⟩

theorem seat93_1497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1468 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1469 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1477 fit),
    True.intro⟩

theorem seat93_1501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(1,9)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1498 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1500 fit),
    True.intro⟩

theorem seat93_1504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1476 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1477 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1469 fit),
    True.intro⟩

theorem seat93_1506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(1,9)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1498 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1500 fit),
    True.intro⟩

theorem seat93_1524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(4,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1519 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1520 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1521 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1522 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1523 fit),
    True.intro⟩

theorem seat93_1526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (5,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat93_1538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-6,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-6,9)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1527 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1528 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1529 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1537 fit),
    True.intro⟩

theorem seat93_1566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1091 fit),
    True.intro⟩

theorem seat93_1570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (0,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1091 fit),
    True.intro⟩

theorem seat93_1573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    True.intro⟩

theorem seat93_1574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-3,7)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_1589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1061 fit),
    True.intro⟩

theorem seat93_1596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-2,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1230 fit),
    True.intro⟩

theorem seat93_1616 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_676 fit),
    True.intro⟩

theorem seat93_1619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1000 fit),
    True.intro⟩

theorem seat93_1620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_1623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_589 fit),
    True.intro⟩

theorem seat93_1624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_585 fit),
    True.intro⟩

theorem seat93_1627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1626 fit),
    True.intro⟩

theorem seat93_1629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_1630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_1676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    True.intro⟩

theorem seat93_1680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1090 fit),
    True.intro⟩

theorem seat93_1698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-3,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1175 fit),
    True.intro⟩

theorem seat93_1718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_1720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1719 fit),
    True.intro⟩

theorem seat93_1738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,13⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(-6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1721 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1737 fit),
    True.intro⟩

theorem seat93_1742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1000 fit),
    True.intro⟩

theorem seat93_1743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_1744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_1751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,11⟩) :
    Win n 7 (tr a (0,5)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1748 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1749 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1750 fit),
    True.intro⟩

theorem seat93_1754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_1772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 7 (tr a (0,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_1773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-2,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    True.intro⟩

theorem seat93_1775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-2,7)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_1800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-5,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1397 fit),
    True.intro⟩

theorem seat93_1804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 7 (tr a (-3,6)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1721 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_792 fit),
    True.intro⟩

theorem seat93_1805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,9⟩) :
    Win n 7 (tr a (-5,6)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_794 fit),
    True.intro⟩

theorem seat93_1819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 7 (tr a (-2,5)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1721 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_792 fit),
    True.intro⟩

theorem seat93_1820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_585 fit),
    True.intro⟩

theorem seat93_1834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1771 fit),
    True.intro⟩

theorem seat93_1835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    True.intro⟩

theorem seat93_1838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (0,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    True.intro⟩

theorem seat93_1850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1093 fit),
    True.intro⟩

theorem seat93_1858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 7 (tr a (-2,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_1859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-4,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_1866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1865 fit),
    True.intro⟩

theorem seat93_1868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_589 fit),
    True.intro⟩

theorem seat93_1869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_585 fit),
    True.intro⟩

theorem seat93_1896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1894 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1895 fit),
    True.intro⟩

theorem seat93_1907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-4,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1288 fit),
    True.intro⟩

theorem seat93_1924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (-2,7)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_1926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,13⟩) :
    Win n 7 (tr a (0,6)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1723 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1721 fit),
    True.intro⟩

theorem seat93_1945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (-3,7)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_1947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,13⟩) :
    Win n 7 (tr a (-1,6)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1723 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1721 fit),
    True.intro⟩

theorem seat93_1952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,13⟩) :
    Win n 7 (tr a (0,5)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1723 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1721 fit),
    True.intro⟩

theorem seat93_1968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,13⟩) :
    Win n 7 (tr a (0,5)) (tr a (7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1963 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1964 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1967 fit),
    True.intro⟩

theorem seat93_1969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 7 (tr a (-1,5)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_860 fit),
    True.intro⟩

theorem seat93_1974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 7 (tr a (-6,7)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1319 fit),
    True.intro⟩

theorem seat93_1985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_1986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-3,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_1988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_2010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-6,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2009 fit),
    True.intro⟩

theorem seat93_2021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 7 (tr a (-5,7)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2009 fit),
    True.intro⟩

theorem seat93_2026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 7 (tr a (-3,6)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2024 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_845 fit),
    True.intro⟩

theorem seat93_2029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 7 (tr a (-6,7)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1319 fit),
    True.intro⟩

theorem seat93_2038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_2039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_2040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,10⟩) :
    Win n 7 (tr a (-4,5)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_848 fit),
    True.intro⟩

theorem seat93_2053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 7 (tr a (-4,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_2054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-6,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_2074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-7,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2073 fit),
    True.intro⟩

theorem seat93_2083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 7 (tr a (-8,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_963 fit),
    True.intro⟩

theorem seat93_2103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_2117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2116 fit),
    True.intro⟩

theorem seat93_2128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 7 (tr a (-3,4)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1174 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_352 fit),
    True.intro⟩

theorem seat93_2135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-7,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat93_2154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 7 (tr a (-5,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1319 fit),
    True.intro⟩

theorem seat93_2155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-7,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1319 fit),
    True.intro⟩

theorem seat93_2174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 7 (tr a (-7,7)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2173 fit),
    True.intro⟩

theorem seat93_2189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 7 (tr a (-7,6)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat93_2237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 7 (tr a (-2,7)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_676 fit),
    True.intro⟩

theorem seat93_2238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-4,7)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_2241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2240 fit),
    True.intro⟩

theorem seat93_2243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_2244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_2347 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2334 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2342 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2346 fit),
    True.intro⟩

theorem seat93_2351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 7 (tr a (-8,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2350 fit),
    True.intro⟩

theorem seat93_2356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-4,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1018 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1029 fit),
    True.intro⟩

theorem seat93_2358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-5,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_0 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2357 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_2 fit),
    True.intro⟩

theorem seat93_2362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-5,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,3)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2359 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_217 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2361 fit),
    True.intro⟩

theorem seat93_2365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,4⟩) :
    Win n 7 (tr a (-7,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2364 fit),
    True.intro⟩

theorem seat93_2371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 7 (tr a (-3,2)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1678 fit),
    True.intro⟩

theorem seat93_2373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem seat93_2381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-5,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2380 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_373 fit),
    True.intro⟩

theorem seat93_2383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2382 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_429 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_430 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem seat93_2389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 7 (tr a (-5,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_0 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2357 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_2 fit),
    True.intro⟩

theorem seat93_2390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_882 fit),
    True.intro⟩

theorem seat93_2392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 7 (tr a (-7,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_882 fit),
    True.intro⟩

theorem seat93_2396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2364 fit),
    True.intro⟩

theorem seat93_2413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 7 (tr a (-5,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_870 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_833 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_837 fit),
    True.intro⟩

theorem seat93_2415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 7 (tr a (-6,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_3 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_901 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_904 fit),
    True.intro⟩

theorem seat93_2416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_938 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_947 fit),
    True.intro⟩

theorem seat93_2423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-5,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,2)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2418 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2422 fit),
    True.intro⟩

theorem seat93_2427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,3⟩) :
    Win n 7 (tr a (-7,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2426 fit),
    True.intro⟩

theorem seat93_2430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_882 fit),
    True.intro⟩

theorem seat93_2445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2444 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_408 fit),
    True.intro⟩

theorem seat93_2450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 7 (tr a (-8,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2449 fit),
    True.intro⟩

theorem seat93_2456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-3,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1512 fit),
    True.intro⟩

theorem seat93_2461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 7 (tr a (-3,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1678 fit),
    True.intro⟩

theorem seat93_2464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-3,2)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,3)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_106 fit),
    True.intro⟩

theorem seat93_2485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,3⟩) :
    Win n 7 (tr a (-5,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_903 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2481 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2484 fit),
    True.intro⟩

theorem seat93_2487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2364 fit),
    True.intro⟩

theorem seat93_2488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2380 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_373 fit),
    True.intro⟩

theorem seat93_2496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2489 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2490 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2491 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2495 fit),
    True.intro⟩

theorem seat93_2500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,3⟩) :
    Win n 7 (tr a (-7,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2495 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2499 fit),
    True.intro⟩

theorem seat93_2503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 7 (tr a (-7,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2350 fit),
    True.intro⟩

theorem seat93_2517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2498 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2516 fit),
    True.intro⟩

theorem seat93_2522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,2⟩) :
    Win n 7 (tr a (-8,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2521 fit),
    True.intro⟩

theorem seat93_2527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 7 (tr a (-4,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1701 fit),
    True.intro⟩

theorem seat93_2529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_926 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2528 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1701 fit),
    True.intro⟩

theorem seat93_2531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 7 (tr a (-4,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_935 fit),
    True.intro⟩

#print axioms seat93_2531

end OMA.S_oeis_a225551.SolUpper93
