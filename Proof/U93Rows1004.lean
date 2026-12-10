import U92Receivers
import U93Rows0701
import U93Rows0702
import U93Rows0703
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0803
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows0904

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,15⟩) :
    Win n 10 (tr a (-2,8)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5758 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5759 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1753 fit),
    True.intro⟩

theorem seat93_5766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 10 (tr a (-7,10)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-7,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5683 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5684 fit),
    True.intro⟩

theorem seat93_5772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 10 (tr a (-5,9)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5768 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2062 fit),
    True.intro⟩

theorem seat93_5781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (-9,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5780 fit),
    True.intro⟩

theorem seat93_5800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 10 (tr a (-1,7)) (tr a (7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1582 fit),
    True.intro⟩

theorem seat93_5801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_5813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 10 (tr a (-4,8)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5768 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2062 fit),
    True.intro⟩

theorem seat93_5819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 10 (tr a (-4,8)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5814 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5817 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1972 fit),
    True.intro⟩

theorem seat93_5820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-5,8)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5728 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5730 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2070 fit),
    True.intro⟩

theorem seat93_5827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-10,10)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5737 fit),
    True.intro⟩

theorem seat93_5828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 10 (tr a (-10,10)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5737 fit),
    True.intro⟩

theorem seat93_5830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,9⟩) :
    Win n 10 (tr a (-10,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5829 fit),
    True.intro⟩

theorem seat93_5873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1367 fit),
    True.intro⟩

theorem seat93_5874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_5875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 10 (tr a (-4,7)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3615 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2105 fit),
    True.intro⟩

theorem seat93_5876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-5,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1950 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    True.intro⟩

theorem seat93_5877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_5879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-5,8)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3615 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2105 fit),
    True.intro⟩

theorem seat93_5882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-6,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2105 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2106 fit),
    True.intro⟩

theorem seat93_5890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,9⟩) :
    Win n 10 (tr a (-9,9)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2157 fit),
    True.intro⟩

theorem seat93_5891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 10 (tr a (-9,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2157 fit),
    True.intro⟩

theorem seat93_5892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,9⟩) :
    Win n 10 (tr a (-11,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4657 fit),
    True.intro⟩

theorem seat93_5899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-10,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5737 fit),
    True.intro⟩

theorem seat93_5906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-9,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5905 fit),
    True.intro⟩

theorem seat93_5917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-7,9)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5915 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2680 fit),
    True.intro⟩

theorem seat93_5919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-9,9)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2682 fit),
    True.intro⟩

theorem seat93_5921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-10,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5737 fit),
    True.intro⟩

theorem seat93_5927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,9⟩) :
    Win n 10 (tr a (-10,9)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5829 fit),
    True.intro⟩

theorem seat93_5928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,9⟩) :
    Win n 10 (tr a (-9,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2157 fit),
    True.intro⟩

theorem seat93_5932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-7,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2075 fit),
    True.intro⟩

theorem seat93_5933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-9,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2654 fit),
    True.intro⟩

theorem seat93_6003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-5,9)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-5,9)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6002 fit),
    True.intro⟩

theorem seat93_6008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1801 fit),
    True.intro⟩

theorem seat93_6011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1916 fit),
    True.intro⟩

theorem seat93_6012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_6107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-8,7)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2654 fit),
    True.intro⟩

theorem seat93_6109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,7⟩) :
    Win n 10 (tr a (-10,7)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6108 fit),
    True.intro⟩

theorem seat93_6112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 10 (tr a (-7,6)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_853 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_885 fit),
    True.intro⟩

theorem seat93_6114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 10 (tr a (-9,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2433 fit),
    True.intro⟩

theorem seat93_6118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,6⟩) :
    Win n 10 (tr a (-10,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,5)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2433 fit),
    True.intro⟩

theorem seat93_6123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-8,6)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2656 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2663 fit),
    True.intro⟩

theorem seat93_6124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 10 (tr a (-8,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2452 fit),
    True.intro⟩

theorem seat93_6128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 10 (tr a (-9,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6127 fit),
    True.intro⟩

theorem seat93_6136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-8,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6135 fit),
    True.intro⟩

theorem seat93_6138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,6⟩) :
    Win n 10 (tr a (-10,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6137 fit),
    True.intro⟩

theorem seat93_6144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 10 (tr a (-9,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2399 fit),
    True.intro⟩

theorem seat93_6164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-8,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2353 fit),
    True.intro⟩

theorem seat93_6168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 10 (tr a (-9,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6167 fit),
    True.intro⟩

theorem seat93_6171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 10 (tr a (-7,6)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2688 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3744 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3747 fit),
    True.intro⟩

theorem seat93_6173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-8,6)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2656 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2663 fit),
    True.intro⟩

theorem seat93_6179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,8⟩) :
    Win n 10 (tr a (-10,7)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,6)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2663 fit),
    True.intro⟩

theorem seat93_6182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,6⟩) :
    Win n 10 (tr a (-10,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6137 fit),
    True.intro⟩

theorem seat93_6184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 10 (tr a (-8,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2433 fit),
    True.intro⟩

theorem seat93_6186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,4⟩) :
    Win n 10 (tr a (-8,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2524 fit),
    True.intro⟩

theorem seat93_6190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 10 (tr a (-9,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6189 fit),
    True.intro⟩

theorem seat93_6193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 10 (tr a (-10,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6137 fit),
    True.intro⟩

theorem seat93_6195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6194 fit),
    True.intro⟩

theorem seat93_6210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-7,5)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2353 fit),
    True.intro⟩

theorem seat93_6211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 10 (tr a (-9,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2506 fit),
    True.intro⟩

theorem seat93_6214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6185 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2506 fit),
    True.intro⟩

theorem seat93_6225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 10 (tr a (-8,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6222 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6224 fit),
    True.intro⟩

theorem seat93_6227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6226 fit),
    True.intro⟩

theorem seat93_6230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4011 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2575 fit),
    True.intro⟩

theorem seat93_6235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,6⟩) :
    Win n 10 (tr a (-10,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6137 fit),
    True.intro⟩

theorem seat93_6238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,6⟩) :
    Win n 10 (tr a (-10,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6137 fit),
    True.intro⟩

theorem seat93_6244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6194 fit),
    True.intro⟩

theorem seat93_6306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 10 (tr a (-8,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2433 fit),
    True.intro⟩

theorem seat93_6318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 10 (tr a (-8,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2506 fit),
    True.intro⟩

theorem seat93_6320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,3⟩) :
    Win n 10 (tr a (-8,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3833 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3865 fit),
    True.intro⟩

theorem seat93_6324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 10 (tr a (-9,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6323 fit),
    True.intro⟩

theorem seat93_6340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 10 (tr a (-8,5)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6337 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6338 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6339 fit),
    True.intro⟩

theorem seat93_6341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6194 fit),
    True.intro⟩

theorem seat93_6344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 10 (tr a (-7,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2452 fit),
    True.intro⟩

theorem seat93_6345 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3853 fit),
    True.intro⟩

theorem seat93_6348 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6319 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3853 fit),
    True.intro⟩

theorem seat93_6351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6226 fit),
    True.intro⟩

theorem seat93_6353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 10 (tr a (-8,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3853 fit),
    True.intro⟩

theorem seat93_6355 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,3⟩) :
    Win n 10 (tr a (-8,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3926 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3939 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3944 fit),
    True.intro⟩

theorem seat93_6359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 10 (tr a (-9,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6358 fit),
    True.intro⟩

theorem seat93_6362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6226 fit),
    True.intro⟩

theorem seat93_6364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 10 (tr a (-10,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6363 fit),
    True.intro⟩

theorem seat93_6373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,3)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2524 fit),
    True.intro⟩

theorem seat93_6374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 10 (tr a (-9,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3931 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3935 fit),
    True.intro⟩

theorem seat93_6377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,3⟩) :
    Win n 10 (tr a (-10,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6354 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3935 fit),
    True.intro⟩

theorem seat93_6385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,2)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3816 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6384 fit),
    True.intro⟩

theorem seat93_6387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 10 (tr a (-8,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3931 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3935 fit),
    True.intro⟩

theorem seat93_6394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 10 (tr a (-8,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6391 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6392 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6393 fit),
    True.intro⟩

theorem seat93_6396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,2⟩) :
    Win n 10 (tr a (-10,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6395 fit),
    True.intro⟩

theorem seat93_6401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3977 fit),
    True.intro⟩

theorem seat93_6406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6226 fit),
    True.intro⟩

theorem seat93_6409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6226 fit),
    True.intro⟩

theorem seat93_6415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6363 fit),
    True.intro⟩

theorem seat93_6426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6194 fit),
    True.intro⟩

theorem seat93_6441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 10 (tr a (-8,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6439 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6440 fit),
    True.intro⟩

theorem seat93_6442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 10 (tr a (-10,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6363 fit),
    True.intro⟩

theorem seat93_6445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 10 (tr a (-7,2)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3833 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3865 fit),
    True.intro⟩

theorem seat93_6447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 10 (tr a (-9,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4454 fit),
    True.intro⟩

theorem seat93_6451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,3⟩) :
    Win n 10 (tr a (-10,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,1)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4454 fit),
    True.intro⟩

theorem seat93_6456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 10 (tr a (-10,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6363 fit),
    True.intro⟩

theorem seat93_6463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 10 (tr a (-8,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3931 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3935 fit),
    True.intro⟩

theorem seat93_6464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,3⟩) :
    Win n 10 (tr a (-8,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4466 fit),
    True.intro⟩

theorem seat93_6468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 10 (tr a (-9,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,1)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6467 fit),
    True.intro⟩

theorem seat93_6471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,3⟩) :
    Win n 10 (tr a (-10,3)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6363 fit),
    True.intro⟩

theorem seat93_6472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 10 (tr a (-10,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6395 fit),
    True.intro⟩

theorem seat93_6507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 10 (tr a (-7,1)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3926 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3939 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3944 fit),
    True.intro⟩

theorem seat93_6512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 10 (tr a (-9,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_6516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,3⟩) :
    Win n 10 (tr a (-10,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6515 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_6521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 10 (tr a (-10,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6395 fit),
    True.intro⟩

theorem seat93_6528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 10 (tr a (-8,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4454 fit),
    True.intro⟩

theorem seat93_6529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,3⟩) :
    Win n 10 (tr a (-8,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4466 fit),
    True.intro⟩

theorem seat93_6532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 10 (tr a (-9,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,0)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6531 fit),
    True.intro⟩

theorem seat93_6535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,2⟩) :
    Win n 10 (tr a (-10,2)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6395 fit),
    True.intro⟩

theorem seat93_6537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 10 (tr a (-10,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6536 fit),
    True.intro⟩

theorem seat93_6552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,0)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3975 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6548 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6551 fit),
    True.intro⟩

theorem seat93_6554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 10 (tr a (-8,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_6556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 10 (tr a (-8,0)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_6563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 10 (tr a (-8,0)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6560 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6562 fit),
    True.intro⟩

theorem seat93_6565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,2⟩) :
    Win n 10 (tr a (-10,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6564 fit),
    True.intro⟩

theorem seat93_6569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3977 fit),
    True.intro⟩

theorem seat93_6574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 10 (tr a (-10,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6395 fit),
    True.intro⟩

theorem seat93_6582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6536 fit),
    True.intro⟩

theorem seat93_6590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 10 (tr a (-10,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6363 fit),
    True.intro⟩

theorem seat93_6655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_769 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_771 fit),
    True.intro⟩

theorem seat93_6792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 10 (tr a (-9,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6202 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_968 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_973 fit),
    True.intro⟩

theorem seat93_6827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-7,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6824 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6826 fit),
    True.intro⟩

theorem seat93_6851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3814 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3819 fit),
    True.intro⟩

theorem seat93_6865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6194 fit),
    True.intro⟩

theorem seat93_6867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 10 (tr a (-10,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6194 fit),
    True.intro⟩

theorem seat93_6882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4359 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4360 fit),
    True.intro⟩

theorem seat93_6888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6226 fit),
    True.intro⟩

#print axioms seat93_6888

end OMA.S_oeis_a225551.SolUpper93
