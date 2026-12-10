import U92Receivers
import U93Rows0300
import U93Rows0400
import U93Rows0401
import U93Rows0500
import U93Rows0501

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_1397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 6 (tr a (-5,7)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_1399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 6 (tr a (-2,6)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_1401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,12⟩) :
    Win n 6 (tr a (0,5)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1098 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1097 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_843 fit),
    True.intro⟩

theorem seat93_1404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (-3,6)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1166 fit),
    True.intro⟩

theorem seat93_1415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 6 (tr a (-4,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1414 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_875 fit),
    True.intro⟩

theorem seat93_1469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_191 fit),
    True.intro⟩

theorem seat93_1477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,0)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_54 fit),
    True.intro⟩

theorem seat93_1486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-4,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_176 fit),
    True.intro⟩

theorem seat93_1489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_249 fit),
    True.intro⟩

theorem seat93_1499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2243 fit),
    True.intro⟩

theorem seat93_1520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-5,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_249 fit),
    True.intro⟩

theorem seat93_1523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_23 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    True.intro⟩

theorem seat93_1528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (5,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_191 fit),
    True.intro⟩

theorem seat93_1588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_990 fit),
    True.intro⟩

theorem seat93_1615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_699 fit),
    True.intro⟩

theorem seat93_1618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1617 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_560 fit),
    True.intro⟩

theorem seat93_1626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_1717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 6 (tr a (0,7)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_733 fit),
    True.intro⟩

theorem seat93_1719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-2,6)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_675 fit),
    True.intro⟩

theorem seat93_1721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,11⟩) :
    Win n 6 (tr a (-1,5)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_708 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_720 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_705 fit),
    True.intro⟩

theorem seat93_1723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,5)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1722 fit),
    True.intro⟩

theorem seat93_1737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,13⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1725 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1726 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1736 fit),
    True.intro⟩

theorem seat93_1749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat93_1750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,0)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_54 fit),
    True.intro⟩

theorem seat93_1771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_733 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1716 fit),
    True.intro⟩

theorem seat93_1848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (-1,6)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_679 fit),
    True.intro⟩

theorem seat93_1849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_699 fit),
    True.intro⟩

theorem seat93_1865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-3,6)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat93_1893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_1894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_1895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-6,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_793 fit),
    True.intro⟩

theorem seat93_1923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_733 fit),
    True.intro⟩

theorem seat93_1925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_733 fit),
    True.intro⟩

theorem seat93_1944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 6 (tr a (-2,7)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    True.intro⟩

theorem seat93_1946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 6 (tr a (-1,6)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    True.intro⟩

theorem seat93_1964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat93_1967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat93_2008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 6 (tr a (-4,7)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2007 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_2009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 6 (tr a (-6,7)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_2022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 6 (tr a (-3,6)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2007 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_2024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,12⟩) :
    Win n 6 (tr a (-1,5)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1098 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1097 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_843 fit),
    True.intro⟩

theorem seat93_2027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1278 fit),
    True.intro⟩

theorem seat93_2072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 6 (tr a (-5,7)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat93_2073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 6 (tr a (-7,7)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat93_2081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-6,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat93_2082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (-6,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat93_2116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 6 (tr a (-6,5)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_875 fit),
    True.intro⟩

theorem seat93_2127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1699 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_79 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1017 fit),
    True.intro⟩

theorem seat93_2133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 6 (tr a (-6,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat93_2138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 6 (tr a (-6,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_875 fit),
    True.intro⟩

theorem seat93_2153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 6 (tr a (-3,7)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1277 fit),
    True.intro⟩

theorem seat93_2172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 6 (tr a (-5,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_2173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 6 (tr a (-7,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_875 fit),
    True.intro⟩

theorem seat93_2188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-5,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_2240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_2331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 6 (tr a (-6,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_881 fit),
    True.intro⟩

theorem seat93_2333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 6 (tr a (-4,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_893 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_900 fit),
    True.intro⟩

theorem seat93_2342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,3⟩) :
    Win n 6 (tr a (-4,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2336 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2341 fit),
    True.intro⟩

theorem seat93_2346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 6 (tr a (-5,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2345 fit),
    True.intro⟩

theorem seat93_2349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,4⟩) :
    Win n 6 (tr a (-6,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_881 fit),
    True.intro⟩

theorem seat93_2350 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 6 (tr a (-6,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_946 fit),
    True.intro⟩

theorem seat93_2357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 6 (tr a (-4,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_847 fit),
    True.intro⟩

theorem seat93_2361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 6 (tr a (-5,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1665 fit),
    True.intro⟩

theorem seat93_2364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,3⟩) :
    Win n 6 (tr a (-6,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2334 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1665 fit),
    True.intro⟩

theorem seat93_2370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 6 (tr a (-3,2)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1510 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2451 fit),
    True.intro⟩

theorem seat93_2372 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 6 (tr a (-4,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1665 fit),
    True.intro⟩

theorem seat93_2380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 6 (tr a (-4,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2379 fit),
    True.intro⟩

theorem seat93_2387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 6 (tr a (-6,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_881 fit),
    True.intro⟩

theorem seat93_2395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 6 (tr a (-6,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_946 fit),
    True.intro⟩

theorem seat93_2418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 6 (tr a (-3,2)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_923 fit),
    True.intro⟩

theorem seat93_2422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 6 (tr a (-5,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2420 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2421 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_419 fit),
    True.intro⟩

theorem seat93_2426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,3⟩) :
    Win n 6 (tr a (-6,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,1)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2425 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_419 fit),
    True.intro⟩

theorem seat93_2431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 6 (tr a (-6,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_946 fit),
    True.intro⟩

theorem seat93_2438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 6 (tr a (-4,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1665 fit),
    True.intro⟩

theorem seat93_2444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,3⟩) :
    Win n 6 (tr a (-4,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2443 fit),
    True.intro⟩

theorem seat93_2447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 6 (tr a (-6,3)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_946 fit),
    True.intro⟩

theorem seat93_2449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 6 (tr a (-6,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2448 fit),
    True.intro⟩

theorem seat93_2463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 6 (tr a (-3,2)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_923 fit),
    True.intro⟩

theorem seat93_2465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-4,2)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_116 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_129 fit),
    True.intro⟩

theorem seat93_2481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,3⟩) :
    Win n 6 (tr a (-4,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_923 fit),
    True.intro⟩

theorem seat93_2484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 6 (tr a (-5,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2482 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2483 fit),
    True.intro⟩

theorem seat93_2490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 6 (tr a (-3,1)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2336 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2341 fit),
    True.intro⟩

theorem seat93_2495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 6 (tr a (-5,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_2499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,3⟩) :
    Win n 6 (tr a (-6,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_2504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 6 (tr a (-6,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2448 fit),
    True.intro⟩

theorem seat93_2511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 6 (tr a (-4,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2420 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2421 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_419 fit),
    True.intro⟩

theorem seat93_2512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,3⟩) :
    Win n 6 (tr a (-4,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2443 fit),
    True.intro⟩

theorem seat93_2516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 6 (tr a (-5,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,0)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2515 fit),
    True.intro⟩

theorem seat93_2519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,2⟩) :
    Win n 6 (tr a (-6,2)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2448 fit),
    True.intro⟩

theorem seat93_2521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 6 (tr a (-6,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2520 fit),
    True.intro⟩

theorem seat93_2540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 6 (tr a (-3,1)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_930 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2536 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2539 fit),
    True.intro⟩

theorem seat93_2541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-4,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2420 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2421 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_419 fit),
    True.intro⟩

theorem seat93_2547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 6 (tr a (-4,0)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2546 fit),
    True.intro⟩

theorem seat93_2549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,2⟩) :
    Win n 6 (tr a (-6,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2548 fit),
    True.intro⟩

theorem seat93_2553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-4,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2546 fit),
    True.intro⟩

theorem seat93_2557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-5,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2556 fit),
    True.intro⟩

theorem seat93_2558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-5,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_926 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_927 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_934 fit),
    True.intro⟩

theorem seat93_2563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 6 (tr a (-6,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2448 fit),
    True.intro⟩

theorem seat93_2571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 6 (tr a (-6,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2520 fit),
    True.intro⟩

theorem seat93_2579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 6 (tr a (-6,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_946 fit),
    True.intro⟩

theorem seat93_2628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-5,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_2687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-6,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat93_2689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 6 (tr a (-5,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_793 fit),
    True.intro⟩

theorem seat93_2755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_58 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1890 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_62 fit),
    True.intro⟩

theorem seat93_2758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,5)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1065 fit),
    True.intro⟩

theorem seat93_2850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_249 fit),
    True.intro⟩

theorem seat93_2869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-4,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_191 fit),
    True.intro⟩

theorem seat93_2873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2243 fit),
    True.intro⟩

theorem seat93_2876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,0)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_54 fit),
    True.intro⟩

theorem seat93_2878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,10⟩) :
    Win n 6 (tr a (0,4)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_337 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_2884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_23 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    True.intro⟩

theorem seat93_2892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-5,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_176 fit),
    True.intro⟩

theorem seat93_2936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-6,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_249 fit),
    True.intro⟩

theorem seat93_2939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2243 fit),
    True.intro⟩

theorem seat93_2944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (6,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_191 fit),
    True.intro⟩

theorem seat93_3067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_990 fit),
    True.intro⟩

theorem seat93_3213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,0)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_54 fit),
    True.intro⟩

theorem seat93_3273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 6 (tr a (-2,6)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_675 fit),
    True.intro⟩

theorem seat93_3277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,5)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3276 fit),
    True.intro⟩

theorem seat93_3289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,13⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-8,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3278 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3279 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,8,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3281 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3288 fit),
    True.intro⟩

theorem seat93_3299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 6 (tr a (-1,6)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_994 fit),
    True.intro⟩

theorem seat93_3300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1089 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_675 fit),
    True.intro⟩

theorem seat93_3314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-3,6)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat93_3398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_3571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 6 (tr a (-1,6)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_679 fit),
    True.intro⟩

theorem seat93_3815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 6 (tr a (-6,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2448 fit),
    True.intro⟩

theorem seat93_3837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 6 (tr a (-4,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_370 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3836 fit),
    True.intro⟩

theorem seat93_3838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,2⟩) :
    Win n 6 (tr a (-6,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2520 fit),
    True.intro⟩

theorem seat93_3841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 6 (tr a (-3,0)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2443 fit),
    True.intro⟩

theorem seat93_3842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 6 (tr a (-4,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2546 fit),
    True.intro⟩

#print axioms seat93_3842

end OMA.S_oeis_a225551.SolUpper93
