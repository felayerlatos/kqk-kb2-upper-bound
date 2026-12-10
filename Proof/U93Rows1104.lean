import U92Receivers
import U93Rows0703
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0803
import U93Rows0804
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows0904
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U93Rows1004
import U93Rows1005

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5879 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    True.intro⟩

theorem seat93_5893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,9⟩) :
    Win n 11 (tr a (-10,9)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-10,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5892 fit),
    True.intro⟩

theorem seat93_5920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-9,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5907 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5917 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5919 fit),
    True.intro⟩

theorem seat93_5922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 11 (tr a (-11,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5921 fit),
    True.intro⟩

theorem seat93_5924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 11 (tr a (-11,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5921 fit),
    True.intro⟩

theorem seat93_5934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-9,9)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5931 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5933 fit),
    True.intro⟩

theorem seat93_5935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,9⟩) :
    Win n 11 (tr a (-11,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5830 fit),
    True.intro⟩

theorem seat93_6000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-3,9)) (tr a (-2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3001 fit),
    True.intro⟩

theorem seat93_6004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3489 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3491 fit),
    True.intro⟩

theorem seat93_6009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3000 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3009 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6007 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6008 fit),
    True.intro⟩

theorem seat93_6010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1882 fit),
    True.intro⟩

theorem seat93_6013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2251 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2252 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6011 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6012 fit),
    True.intro⟩

theorem seat93_6104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2698 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2699 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2702 fit),
    True.intro⟩

theorem seat93_6105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2143 fit),
    True.intro⟩

theorem seat93_6110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6106 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6109 fit),
    True.intro⟩

theorem seat93_6115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6111 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6112 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6114 fit),
    True.intro⟩

theorem seat93_6119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,8⟩) :
    Win n 11 (tr a (-11,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6116 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6118 fit),
    True.intro⟩

theorem seat93_6129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-10,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6124 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6128 fit),
    True.intro⟩

theorem seat93_6139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6138 fit),
    True.intro⟩

theorem seat93_6140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-9,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2400 fit),
    True.intro⟩

theorem seat93_6145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 11 (tr a (-10,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6141 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6142 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6144 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2400 fit),
    True.intro⟩

theorem seat93_6162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2698 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2699 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2702 fit),
    True.intro⟩

theorem seat93_6169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-10,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6164 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6168 fit),
    True.intro⟩

theorem seat93_6172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 11 (tr a (-7,6)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3625 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3626 fit),
    True.intro⟩

theorem seat93_6180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-10,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,7)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6178 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2664 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6179 fit),
    True.intro⟩

theorem seat93_6191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 11 (tr a (-10,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6190 fit),
    True.intro⟩

theorem seat93_6196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,6⟩) :
    Win n 11 (tr a (-12,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6195 fit),
    True.intro⟩

theorem seat93_6201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-8,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2434 fit),
    True.intro⟩

theorem seat93_6205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 11 (tr a (-9,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6202 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_968 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6204 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2434 fit),
    True.intro⟩

theorem seat93_6207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-8,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_886 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_974 fit),
    True.intro⟩

theorem seat93_6208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,6)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6138 fit),
    True.intro⟩

theorem seat93_6212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-9,6)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6209 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6210 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6211 fit),
    True.intro⟩

theorem seat93_6215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,8⟩) :
    Win n 11 (tr a (-11,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6214 fit),
    True.intro⟩

theorem seat93_6228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 11 (tr a (-9,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6227 fit),
    True.intro⟩

theorem seat93_6231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6229 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6230 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2576 fit),
    True.intro⟩

theorem seat93_6237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6138 fit),
    True.intro⟩

theorem seat93_6239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,6⟩) :
    Win n 11 (tr a (-11,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6238 fit),
    True.intro⟩

theorem seat93_6241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,6⟩) :
    Win n 11 (tr a (-11,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6238 fit),
    True.intro⟩

theorem seat93_6245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,8⟩) :
    Win n 11 (tr a (-10,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6214 fit),
    True.intro⟩

theorem seat93_6307 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-8,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2400 fit),
    True.intro⟩

theorem seat93_6309 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3854 fit),
    True.intro⟩

theorem seat93_6313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 11 (tr a (-9,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3814 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6312 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3854 fit),
    True.intro⟩

theorem seat93_6325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 11 (tr a (-10,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6320 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6324 fit),
    True.intro⟩

theorem seat93_6335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 11 (tr a (-10,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6214 fit),
    True.intro⟩

theorem seat93_6342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 11 (tr a (-9,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6336 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6340 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6341 fit),
    True.intro⟩

theorem seat93_6346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-9,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6343 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6344 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6345 fit),
    True.intro⟩

theorem seat93_6349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,5⟩) :
    Win n 11 (tr a (-11,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6345 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6348 fit),
    True.intro⟩

theorem seat93_6360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6359 fit),
    True.intro⟩

theorem seat93_6365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 11 (tr a (-12,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6364 fit),
    True.intro⟩

theorem seat93_6371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 11 (tr a (-9,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6227 fit),
    True.intro⟩

theorem seat93_6375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6373 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6352 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6374 fit),
    True.intro⟩

theorem seat93_6378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,4⟩) :
    Win n 11 (tr a (-11,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6376 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6377 fit),
    True.intro⟩

theorem seat93_6386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 11 (tr a (-7,2)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2534 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4009 fit),
    True.intro⟩

theorem seat93_6388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3978 fit),
    True.intro⟩

theorem seat93_6397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6396 fit),
    True.intro⟩

theorem seat93_6402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6398 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6399 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3978 fit),
    True.intro⟩

theorem seat93_6408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 11 (tr a (-9,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6227 fit),
    True.intro⟩

theorem seat93_6410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 11 (tr a (-11,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6409 fit),
    True.intro⟩

theorem seat93_6412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 11 (tr a (-11,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6409 fit),
    True.intro⟩

theorem seat93_6416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6376 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6377 fit),
    True.intro⟩

theorem seat93_6428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 11 (tr a (-9,5)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6336 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6340 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6341 fit),
    True.intro⟩

theorem seat93_6429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,5⟩) :
    Win n 11 (tr a (-11,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6195 fit),
    True.intro⟩

theorem seat93_6431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 11 (tr a (-11,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6195 fit),
    True.intro⟩

theorem seat93_6434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 11 (tr a (-9,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6190 fit),
    True.intro⟩

theorem seat93_6436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 11 (tr a (-10,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6345 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6348 fit),
    True.intro⟩

theorem seat93_6443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6437 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6442 fit),
    True.intro⟩

theorem seat93_6448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6445 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6447 fit),
    True.intro⟩

theorem seat93_6452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,3⟩) :
    Win n 11 (tr a (-11,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6447 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6451 fit),
    True.intro⟩

theorem seat93_6455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 11 (tr a (-11,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6409 fit),
    True.intro⟩

theorem seat93_6469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6464 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6468 fit),
    True.intro⟩

theorem seat93_6473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,3⟩) :
    Win n 11 (tr a (-12,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6472 fit),
    True.intro⟩

theorem seat93_6502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,3⟩) :
    Win n 11 (tr a (-9,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6320 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6324 fit),
    True.intro⟩

theorem seat93_6504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6376 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6377 fit),
    True.intro⟩

theorem seat93_6505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6396 fit),
    True.intro⟩

theorem seat93_6513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,1)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6506 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6507 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6512 fit),
    True.intro⟩

theorem seat93_6517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,3⟩) :
    Win n 11 (tr a (-11,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6516 fit),
    True.intro⟩

theorem seat93_6520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 11 (tr a (-11,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6364 fit),
    True.intro⟩

theorem seat93_6533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6532 fit),
    True.intro⟩

theorem seat93_6538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,2⟩) :
    Win n 11 (tr a (-12,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6537 fit),
    True.intro⟩

theorem seat93_6543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4361 fit),
    True.intro⟩

theorem seat93_6555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 11 (tr a (-7,0)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3960 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6554 fit),
    True.intro⟩

theorem seat93_6557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,0)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_6566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6559 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6565 fit),
    True.intro⟩

theorem seat93_6570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6567 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6568 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_6576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 11 (tr a (-9,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6396 fit),
    True.intro⟩

theorem seat93_6577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,2⟩) :
    Win n 11 (tr a (-11,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6472 fit),
    True.intro⟩

theorem seat93_6579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,2⟩) :
    Win n 11 (tr a (-11,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6472 fit),
    True.intro⟩

theorem seat93_6583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6516 fit),
    True.intro⟩

theorem seat93_6592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6437 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6442 fit),
    True.intro⟩

theorem seat93_6593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 11 (tr a (-11,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6364 fit),
    True.intro⟩

theorem seat93_6595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 11 (tr a (-11,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6364 fit),
    True.intro⟩

theorem seat93_6653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat93_6654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_6789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6106 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6109 fit),
    True.intro⟩

theorem seat93_6790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-9,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_886 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_974 fit),
    True.intro⟩

theorem seat93_6793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 11 (tr a (-10,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6200 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6792 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_974 fit),
    True.intro⟩

theorem seat93_6828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 11 (tr a (-7,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2434 fit),
    True.intro⟩

theorem seat93_6829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-9,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3820 fit),
    True.intro⟩

theorem seat93_6849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 11 (tr a (-9,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6336 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6340 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6341 fit),
    True.intro⟩

theorem seat93_6852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 11 (tr a (-10,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6308 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3820 fit),
    True.intro⟩

theorem seat93_6863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-10,6)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6116 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6118 fit),
    True.intro⟩

theorem seat93_6868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,5⟩) :
    Win n 11 (tr a (-12,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6409 fit),
    True.intro⟩

theorem seat93_6872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-8,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3898 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3899 fit),
    True.intro⟩

theorem seat93_6875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 11 (tr a (-9,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3899 fit),
    True.intro⟩

theorem seat93_6880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6437 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6442 fit),
    True.intro⟩

theorem seat93_6883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6881 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4491 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6882 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4361 fit),
    True.intro⟩

theorem seat93_6889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6345 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6348 fit),
    True.intro⟩

theorem seat93_6899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 11 (tr a (-9,5)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6124 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6128 fit),
    True.intro⟩

theorem seat93_6903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,5⟩) :
    Win n 11 (tr a (-11,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6195 fit),
    True.intro⟩

theorem seat93_6954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 11 (tr a (-6,3)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2469 fit),
    True.intro⟩

theorem seat93_6971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 11 (tr a (-7,1)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4356 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4492 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4493 fit),
    True.intro⟩

theorem seat93_6973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_6976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3978 fit),
    True.intro⟩

theorem seat93_6977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,0)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3960 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6554 fit),
    True.intro⟩

theorem seat93_6980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 11 (tr a (-9,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6979 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6554 fit),
    True.intro⟩

theorem seat93_6983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,0)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_6984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 11 (tr a (-7,0)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3960 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6554 fit),
    True.intro⟩

theorem seat93_7019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7013 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7018 fit),
    True.intro⟩

theorem seat93_7020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6567 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6568 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_7026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6447 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6451 fit),
    True.intro⟩

theorem seat93_7059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,3⟩) :
    Win n 11 (tr a (-9,2)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6359 fit),
    True.intro⟩

theorem seat93_7061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6447 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6451 fit),
    True.intro⟩

theorem seat93_7062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7013 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7018 fit),
    True.intro⟩

theorem seat93_7067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7063 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7064 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7066 fit),
    True.intro⟩

theorem seat93_7070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,3⟩) :
    Win n 11 (tr a (-11,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7068 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7069 fit),
    True.intro⟩

theorem seat93_7073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 11 (tr a (-11,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6472 fit),
    True.intro⟩

theorem seat93_7082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6532 fit),
    True.intro⟩

theorem seat93_7086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,2⟩) :
    Win n 11 (tr a (-12,1)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7085 fit),
    True.intro⟩

theorem seat93_7090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3960 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6554 fit),
    True.intro⟩

theorem seat93_7091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 11 (tr a (-9,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6979 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6554 fit),
    True.intro⟩

#print axioms seat93_7091

end OMA.S_oeis_a225551.SolUpper93
