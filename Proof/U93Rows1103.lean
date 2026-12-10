import U92Receivers
import U93Rows0802
import U93Rows0803
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U93Rows1004

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1369 fit),
    True.intro⟩

theorem seat93_4722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4720 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4721 fit),
    True.intro⟩

theorem seat93_4723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3230 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3231 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3237 fit),
    True.intro⟩

theorem seat93_4726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1369 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4725 fit),
    True.intro⟩

theorem seat93_4735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1369 fit),
    True.intro⟩

theorem seat93_4736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_748 fit),
    True.intro⟩

theorem seat93_4755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3532 fit),
    True.intro⟩

theorem seat93_4757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4756 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3459 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    True.intro⟩

theorem seat93_4762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-5,7)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1281 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1323 fit),
    True.intro⟩

theorem seat93_4763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,12⟩) :
    Win n 11 (tr a (-6,7)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2107 fit),
    True.intro⟩

theorem seat93_4764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 11 (tr a (-6,7)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2044 fit),
    True.intro⟩

theorem seat93_4800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3001 fit),
    True.intro⟩

theorem seat93_4803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4801 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4802 fit),
    True.intro⟩

theorem seat93_4808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4807 fit),
    True.intro⟩

theorem seat93_4809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1882 fit),
    True.intro⟩

theorem seat93_4812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2817 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4810 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4811 fit),
    True.intro⟩

theorem seat93_4817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4801 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4802 fit),
    True.intro⟩

theorem seat93_4818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_4905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4892 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4904 fit),
    True.intro⟩

theorem seat93_4906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_4912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(3,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4907 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4908 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4909 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4911 fit),
    True.intro⟩

theorem seat93_4913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_4914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_4917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-3,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4910 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4911 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4909 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4907 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4908 fit),
    True.intro⟩

theorem seat93_4919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4892 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4904 fit),
    True.intro⟩

theorem seat93_4923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,11)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4920 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4921 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4922 fit),
    True.intro⟩

theorem seat93_4926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4903 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4904 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4892 fit),
    True.intro⟩

theorem seat93_4928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,11)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4920 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4921 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4922 fit),
    True.intro⟩

theorem seat93_4957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(4,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4937 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4938 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4954 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4956 fit),
    True.intro⟩

theorem seat93_4959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (5,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_4991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-6,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-6,11)) (children:=[(-1,3),(-1,4),(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4965 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4966 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4990 fit),
    True.intro⟩

theorem seat93_5025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (0,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3347 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3349 fit),
    True.intro⟩

theorem seat93_5026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (0,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    True.intro⟩

theorem seat93_5027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-2,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1598 fit),
    True.intro⟩

theorem seat93_5034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,10)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5033 fit),
    True.intro⟩

theorem seat93_5035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3349 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3347 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3348 fit),
    True.intro⟩

theorem seat93_5040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (0,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1684 fit),
    True.intro⟩

theorem seat93_5046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3372 fit),
    True.intro⟩

theorem seat93_5047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3372 fit),
    True.intro⟩

theorem seat93_5053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1845 fit),
    True.intro⟩

theorem seat93_5058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1861 fit),
    True.intro⟩

theorem seat93_5081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (-1,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3347 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3349 fit),
    True.intro⟩

theorem seat93_5089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,12⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    True.intro⟩

theorem seat93_5091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3095 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3407 fit),
    True.intro⟩

theorem seat93_5092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3407 fit),
    True.intro⟩

theorem seat93_5150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-2,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5149 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3294 fit),
    True.intro⟩

theorem seat93_5159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5149 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3294 fit),
    True.intro⟩

theorem seat93_5216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,10)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5215 fit),
    True.intro⟩

theorem seat93_5257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,15⟩) :
    Win n 11 (tr a (-1,10)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5218 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5256 fit),
    True.intro⟩

theorem seat93_5258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (-1,10)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3089 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3091 fit),
    True.intro⟩

theorem seat93_5284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5260 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3081 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5261 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3478 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5281 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5283 fit),
    True.intro⟩

theorem seat93_5285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3081 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5281 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5283 fit),
    True.intro⟩

theorem seat93_5303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3354 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5302 fit),
    True.intro⟩

theorem seat93_5304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5302 fit),
    True.intro⟩

theorem seat93_5306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,13⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5302 fit),
    True.intro⟩

theorem seat93_5309 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,13⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(-6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1789 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1790 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5308 fit),
    True.intro⟩

theorem seat93_5328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5327 fit),
    True.intro⟩

theorem seat93_5331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5330 fit),
    True.intro⟩

theorem seat93_5367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,11⟩) :
    Win n 11 (tr a (-2,11)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-2,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5366 fit),
    True.intro⟩

theorem seat93_5371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,11⟩) :
    Win n 11 (tr a (-1,11)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5370 fit),
    True.intro⟩

theorem seat93_5379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 11 (tr a (-1,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5370 fit),
    True.intro⟩

theorem seat93_5384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,11⟩) :
    Win n 11 (tr a (-3,11)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-3,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5383 fit),
    True.intro⟩

theorem seat93_5399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 11 (tr a (-3,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-3,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5383 fit),
    True.intro⟩

theorem seat93_5401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,15⟩) :
    Win n 11 (tr a (-1,10)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5218 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5256 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    True.intro⟩

theorem seat93_5402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-3,10)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1845 fit),
    True.intro⟩

theorem seat93_5408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,11⟩) :
    Win n 11 (tr a (-5,11)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-5,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5407 fit),
    True.intro⟩

theorem seat93_5415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3052 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3372 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5414 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5327 fit),
    True.intro⟩

theorem seat93_5416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5327 fit),
    True.intro⟩

theorem seat93_5429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,15⟩) :
    Win n 11 (tr a (0,9)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5218 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5256 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    True.intro⟩

theorem seat93_5430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 11 (tr a (0,9)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5281 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5283 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3081 fit),
    True.intro⟩

theorem seat93_5435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 11 (tr a (-5,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-5,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5407 fit),
    True.intro⟩

theorem seat93_5440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-3,10)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5437 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5439 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1857 fit),
    True.intro⟩

theorem seat93_5442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-5,10)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1861 fit),
    True.intro⟩

theorem seat93_5449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,11⟩) :
    Win n 11 (tr a (-7,11)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-7,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5448 fit),
    True.intro⟩

theorem seat93_5455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4686 fit),
    True.intro⟩

theorem seat93_5459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5458 fit),
    True.intro⟩

theorem seat93_5463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5462 fit),
    True.intro⟩

theorem seat93_5464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2808 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2810 fit),
    True.intro⟩

theorem seat93_5467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5466 fit),
    True.intro⟩

theorem seat93_5496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-7,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1223 fit),
    True.intro⟩

theorem seat93_5497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-7,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_5498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 11 (tr a (0,7)) (tr a (6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3322 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3323 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1912 fit),
    True.intro⟩

theorem seat93_5499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-1,7)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    True.intro⟩

theorem seat93_5500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_5515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-3,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3474 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3475 fit),
    True.intro⟩

theorem seat93_5528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3474 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3475 fit),
    True.intro⟩

theorem seat93_5553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5548 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5552 fit),
    True.intro⟩

theorem seat93_5556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1992 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2003 fit),
    True.intro⟩

theorem seat93_5557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-6,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2012 fit),
    True.intro⟩

theorem seat93_5560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4801 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4802 fit),
    True.intro⟩

theorem seat93_5563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5562 fit),
    True.intro⟩

theorem seat93_5564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1172 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2005 fit),
    True.intro⟩

theorem seat93_5585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,15⟩) :
    Win n 11 (tr a (0,10)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5218 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5256 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    True.intro⟩

theorem seat93_5586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-2,10)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3060 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3063 fit),
    True.intro⟩

theorem seat93_5605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-5,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5548 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5552 fit),
    True.intro⟩

theorem seat93_5619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3410 fit),
    True.intro⟩

theorem seat93_5620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_5621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    True.intro⟩

theorem seat93_5637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1992 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2003 fit),
    True.intro⟩

theorem seat93_5640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5639 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2017 fit),
    True.intro⟩

theorem seat93_5656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-2,9)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5437 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5439 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1857 fit),
    True.intro⟩

theorem seat93_5660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 11 (tr a (-2,9)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5657 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5658 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1785 fit),
    True.intro⟩

theorem seat93_5662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5661 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3386 fit),
    True.intro⟩

theorem seat93_5664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5661 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3386 fit),
    True.intro⟩

theorem seat93_5670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 11 (tr a (-7,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-7,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5448 fit),
    True.intro⟩

theorem seat93_5676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-5,10)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5672 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5675 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4752 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2052 fit),
    True.intro⟩

theorem seat93_5678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-7,10)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-6,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2056 fit),
    True.intro⟩

theorem seat93_5686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,11⟩) :
    Win n 11 (tr a (-9,11)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-9,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5685 fit),
    True.intro⟩

theorem seat93_5693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-6,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3532 fit),
    True.intro⟩

theorem seat93_5704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 11 (tr a (-1,8)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5657 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5658 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1785 fit),
    True.intro⟩

theorem seat93_5705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,13⟩) :
    Win n 11 (tr a (-1,8)) (tr a (6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5307 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5308 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1790 fit),
    True.intro⟩

theorem seat93_5732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-8,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-7,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5727 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3577 fit),
    True.intro⟩

theorem seat93_5756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-4,9)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5672 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5675 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4752 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2052 fit),
    True.intro⟩

theorem seat93_5761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-4,9)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5757 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5760 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4756 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1891 fit),
    True.intro⟩

theorem seat93_5765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 11 (tr a (-9,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-9,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5685 fit),
    True.intro⟩

theorem seat93_5773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-7,10)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-6,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5767 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5772 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2151 fit),
    True.intro⟩

theorem seat93_5774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-9,10)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2158 fit),
    True.intro⟩

theorem seat93_5782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 11 (tr a (-10,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-10,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5781 fit),
    True.intro⟩

theorem seat93_5799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,15⟩) :
    Win n 11 (tr a (-3,8)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5757 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5760 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4756 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1891 fit),
    True.intro⟩

theorem seat93_5802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5800 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5801 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2163 fit),
    True.intro⟩

theorem seat93_5803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4756 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3459 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    True.intro⟩

theorem seat93_5812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-6,9)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-6,9)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5767 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5772 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2151 fit),
    True.intro⟩

theorem seat93_5821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,15⟩) :
    Win n 11 (tr a (-6,9)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5813 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5819 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5820 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2079 fit),
    True.intro⟩

theorem seat93_5822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-7,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5727 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3577 fit),
    True.intro⟩

theorem seat93_5831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,10⟩) :
    Win n 11 (tr a (-12,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5830 fit),
    True.intro⟩

theorem seat93_5872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,15⟩) :
    Win n 11 (tr a (-5,8)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5813 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5819 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5820 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2079 fit),
    True.intro⟩

theorem seat93_5878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5873 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5877 fit),
    True.intro⟩

theorem seat93_5880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-6,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5879 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    True.intro⟩

theorem seat93_5881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-7,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2079 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2086 fit),
    True.intro⟩

theorem seat93_5883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-7,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5876 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5882 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2132 fit),
    True.intro⟩

#print axioms seat93_5883

end OMA.S_oeis_a225551.SolUpper93
