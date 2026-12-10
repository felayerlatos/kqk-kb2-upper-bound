import U92Receivers
import U93Rows0401
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat93_4876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,11⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4859 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4860 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4875 fit),
    True.intro⟩

theorem seat93_4889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-4,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4877 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4878 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4887 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4888 fit),
    True.intro⟩

theorem seat93_4893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4874 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4875 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4859 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4860 fit),
    True.intro⟩

theorem seat93_4899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,11)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4896 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4897 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4898 fit),
    True.intro⟩

theorem seat93_4949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-5,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-5,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4939 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4940 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4947 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4948 fit),
    True.intro⟩

theorem seat93_4951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(4,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4887 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4888 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4878 fit),
    True.intro⟩

theorem seat93_4952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4859 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4860 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4875 fit),
    True.intro⟩

theorem seat93_4960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-6,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_4961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-6,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat93_4962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 7 (tr a (0,5)) (tr a (5,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(5,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4947 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4939 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4940 fit),
    True.intro⟩

theorem seat93_4963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(4,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4887 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4888 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4878 fit),
    True.intro⟩

theorem seat93_4969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_585 fit),
    True.intro⟩

theorem seat93_4972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,11⟩) :
    Win n 7 (tr a (0,5)) (tr a (7,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat93_4989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-8,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-8,11)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4978 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4979 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4980 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4988 fit),
    True.intro⟩

theorem seat93_5030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4749 fit),
    True.intro⟩

theorem seat93_5043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    True.intro⟩

theorem seat93_5222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1174 fit),
    True.intro⟩

theorem seat93_5223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-2,7)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_5227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5226 fit),
    True.intro⟩

theorem seat93_5253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,15⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(-8,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5230 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5231 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,8,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5232 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5252 fit),
    True.intro⟩

theorem seat93_5263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1230 fit),
    True.intro⟩

theorem seat93_5264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_5270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3273 fit),
    True.intro⟩

theorem seat93_5272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1000 fit),
    True.intro⟩

theorem seat93_5273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_5274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,13⟩) :
    Win n 7 (tr a (0,5)) (tr a (8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3277 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3289 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2024 fit),
    True.intro⟩

theorem seat93_5275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-9,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1000 fit),
    True.intro⟩

theorem seat93_5276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-9,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_5291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-3,7)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_5294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1089 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5293 fit),
    True.intro⟩

theorem seat93_5296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-9,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_589 fit),
    True.intro⟩

theorem seat93_5297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-9,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_585 fit),
    True.intro⟩

theorem seat93_5316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-4,7)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_5319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5318 fit),
    True.intro⟩

theorem seat93_5321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-9,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_5322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-9,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_5362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5361 fit),
    True.intro⟩

theorem seat93_5444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 7 (tr a (0,8)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1923 fit),
    True.intro⟩

theorem seat93_5516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 7 (tr a (0,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1174 fit),
    True.intro⟩

theorem seat93_5607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 7 (tr a (-2,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1287 fit),
    True.intro⟩

theorem seat93_5681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 7 (tr a (-2,8)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1944 fit),
    True.intro⟩

theorem seat93_5695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 7 (tr a (-3,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1396 fit),
    True.intro⟩

theorem seat93_5729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 7 (tr a (-2,7)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1396 fit),
    True.intro⟩

theorem seat93_5735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 7 (tr a (-5,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2072 fit),
    True.intro⟩

theorem seat93_5769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1944 fit),
    True.intro⟩

theorem seat93_5777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 7 (tr a (-3,8)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2153 fit),
    True.intro⟩

theorem seat93_5902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 7 (tr a (-4,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2008 fit),
    True.intro⟩

theorem seat93_5909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 7 (tr a (-3,7)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2008 fit),
    True.intro⟩

theorem seat93_5911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,13⟩) :
    Win n 7 (tr a (-1,6)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3277 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3289 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2024 fit),
    True.intro⟩

theorem seat93_5914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (-4,7)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1319 fit),
    True.intro⟩

theorem seat93_6133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-7,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat93_6143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_882 fit),
    True.intro⟩

theorem seat93_6202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 7 (tr a (-7,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_963 fit),
    True.intro⟩

theorem seat93_6222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 7 (tr a (-7,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_882 fit),
    True.intro⟩

theorem seat93_6310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2350 fit),
    True.intro⟩

theorem seat93_6337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 7 (tr a (-7,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_963 fit),
    True.intro⟩

theorem seat93_6383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,1)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6382 fit),
    True.intro⟩

theorem seat93_6391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 7 (tr a (-7,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2449 fit),
    True.intro⟩

theorem seat93_6400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_6438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 7 (tr a (-7,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2350 fit),
    True.intro⟩

theorem seat93_6550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,0)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6549 fit),
    True.intro⟩

theorem seat93_6560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 7 (tr a (-7,0)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_6825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_961 fit),
    True.intro⟩

theorem seat93_7014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 7 (tr a (-7,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2521 fit),
    True.intro⟩

theorem seat93_7358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_79 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1009 fit),
    True.intro⟩

#print axioms seat93_7358

end OMA.S_oeis_a225551.SolUpper93
