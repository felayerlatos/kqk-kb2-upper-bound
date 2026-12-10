import U92Receivers
import U93Rows0702
import U93Rows0800
import U93Rows0801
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

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_3360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 11 (tr a (-2,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-2,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3351 fit),
    True.intro⟩

theorem seat93_3361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 11 (tr a (-2,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3294 fit),
    True.intro⟩

theorem seat93_3365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 11 (tr a (-4,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-4,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3364 fit),
    True.intro⟩

theorem seat93_3373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3372 fit),
    True.intro⟩

theorem seat93_3374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1912 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3323 fit),
    True.intro⟩

theorem seat93_3380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 11 (tr a (-4,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-4,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3364 fit),
    True.intro⟩

theorem seat93_3387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 11 (tr a (-4,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3381 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3385 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3386 fit),
    True.intro⟩

theorem seat93_3391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 11 (tr a (-6,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-6,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3390 fit),
    True.intro⟩

theorem seat93_3408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3407 fit),
    True.intro⟩

theorem seat93_3411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3410 fit),
    True.intro⟩

theorem seat93_3418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3381 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3385 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3386 fit),
    True.intro⟩

theorem seat93_3421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1797 fit),
    True.intro⟩

theorem seat93_3422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-5,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1802 fit),
    True.intro⟩

theorem seat93_3432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-2,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1797 fit),
    True.intro⟩

theorem seat93_3440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 11 (tr a (-2,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3433 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3439 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1811 fit),
    True.intro⟩

theorem seat93_3460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3459 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    True.intro⟩

theorem seat93_3463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3461 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3462 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2094 fit),
    True.intro⟩

theorem seat93_3476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3473 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3474 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3475 fit),
    True.intro⟩

theorem seat93_3479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3477 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3478 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1904 fit),
    True.intro⟩

theorem seat93_3480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3184 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3187 fit),
    True.intro⟩

theorem seat93_3481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-4,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1909 fit),
    True.intro⟩

theorem seat93_3483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-1,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3477 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3478 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1904 fit),
    True.intro⟩

theorem seat93_3484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3322 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3323 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1912 fit),
    True.intro⟩

theorem seat93_3485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-2,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3081 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3082 fit),
    True.intro⟩

theorem seat93_3487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 11 (tr a (-3,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3081 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3082 fit),
    True.intro⟩

theorem seat93_3492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3489 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3491 fit),
    True.intro⟩

theorem seat93_3502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3324 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    True.intro⟩

theorem seat93_3506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-6,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3230 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3231 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3237 fit),
    True.intro⟩

theorem seat93_3512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-5,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1420 fit),
    True.intro⟩

theorem seat93_3514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2012 fit),
    True.intro⟩

theorem seat93_3518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-6,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3516 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3517 fit),
    True.intro⟩

theorem seat93_3529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 11 (tr a (-6,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-6,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3390 fit),
    True.intro⟩

theorem seat93_3533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 11 (tr a (-6,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3530 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3531 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3532 fit),
    True.intro⟩

theorem seat93_3537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 11 (tr a (-8,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-8,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3536 fit),
    True.intro⟩

theorem seat93_3543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3530 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3531 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3532 fit),
    True.intro⟩

theorem seat93_3544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3459 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    True.intro⟩

theorem seat93_3545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-7,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2069 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2076 fit),
    True.intro⟩

theorem seat93_3565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 11 (tr a (-8,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-8,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3536 fit),
    True.intro⟩

theorem seat93_3578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 11 (tr a (-8,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-7,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3566 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3577 fit),
    True.intro⟩

theorem seat93_3582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 11 (tr a (-10,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-10,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3581 fit),
    True.intro⟩

theorem seat93_3594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-8,9)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2158 fit),
    True.intro⟩

theorem seat93_3599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,12⟩) :
    Win n 11 (tr a (-9,9)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3596 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3598 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2192 fit),
    True.intro⟩

theorem seat93_3610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-7,9)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3566 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3577 fit),
    True.intro⟩

theorem seat93_3617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3616 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    True.intro⟩

theorem seat93_3618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-9,9)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2201 fit),
    True.intro⟩

theorem seat93_3622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-8,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2201 fit),
    True.intro⟩

theorem seat93_3627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-8,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3625 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3626 fit),
    True.intro⟩

theorem seat93_3630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 11 (tr a (-9,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3628 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2137 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3629 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3626 fit),
    True.intro⟩

theorem seat93_3703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-6,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_815 fit),
    True.intro⟩

theorem seat93_3705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-7,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3625 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3626 fit),
    True.intro⟩

theorem seat93_3715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 11 (tr a (-7,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3714 fit),
    True.intro⟩

theorem seat93_3737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 11 (tr a (-6,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2044 fit),
    True.intro⟩

theorem seat93_3740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 11 (tr a (-6,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2044 fit),
    True.intro⟩

theorem seat93_3749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-7,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3748 fit),
    True.intro⟩

theorem seat93_3751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 11 (tr a (-7,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2324 fit),
    True.intro⟩

theorem seat93_3762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2143 fit),
    True.intro⟩

theorem seat93_3821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-8,4)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3820 fit),
    True.intro⟩

theorem seat93_3822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 11 (tr a (-6,3)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2469 fit),
    True.intro⟩

theorem seat93_3824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 11 (tr a (-4,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_50 fit),
    True.intro⟩

theorem seat93_3825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 11 (tr a (-6,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2469 fit),
    True.intro⟩

theorem seat93_3855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-7,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3854 fit),
    True.intro⟩

theorem seat93_3883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 11 (tr a (-7,2)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3882 fit),
    True.intro⟩

theorem seat93_3900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-7,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3898 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3899 fit),
    True.intro⟩

theorem seat93_3902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 11 (tr a (-6,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3714 fit),
    True.intro⟩

theorem seat93_3903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-8,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3820 fit),
    True.intro⟩

theorem seat93_3910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 11 (tr a (-7,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3909 fit),
    True.intro⟩

theorem seat93_3921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2576 fit),
    True.intro⟩

theorem seat93_3938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 11 (tr a (-6,1)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3882 fit),
    True.intro⟩

theorem seat93_3979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,1)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3978 fit),
    True.intro⟩

theorem seat93_4001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 11 (tr a (-7,4)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3898 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3899 fit),
    True.intro⟩

theorem seat93_4003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2576 fit),
    True.intro⟩

theorem seat93_4006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-8,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3820 fit),
    True.intro⟩

theorem seat93_4010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2534 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4009 fit),
    True.intro⟩

theorem seat93_4014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 11 (tr a (-9,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4011 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4013 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4009 fit),
    True.intro⟩

theorem seat93_4047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 11 (tr a (-4,5)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_4061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 11 (tr a (-2,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,4)) (t:=(-3,6)) (children:=[(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4060 fit),
    True.intro⟩

theorem seat93_4066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 11 (tr a (-5,4)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1243 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_625 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_572 fit),
    True.intro⟩

theorem seat93_4273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-8,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_886 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_974 fit),
    True.intro⟩

theorem seat93_4292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-8,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2400 fit),
    True.intro⟩

theorem seat93_4293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 11 (tr a (-6,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3714 fit),
    True.intro⟩

theorem seat93_4347 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-8,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3820 fit),
    True.intro⟩

theorem seat93_4351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 11 (tr a (-6,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3909 fit),
    True.intro⟩

theorem seat93_4362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4361 fit),
    True.intro⟩

theorem seat93_4376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 11 (tr a (-8,3)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2576 fit),
    True.intro⟩

theorem seat93_4377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 11 (tr a (-6,2)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3909 fit),
    True.intro⟩

theorem seat93_4380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 11 (tr a (-3,3)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4379 fit),
    True.intro⟩

theorem seat93_4381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 11 (tr a (-5,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_50 fit),
    True.intro⟩

theorem seat93_4385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 11 (tr a (-7,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2534 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4009 fit),
    True.intro⟩

theorem seat93_4387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 11 (tr a (-7,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3882 fit),
    True.intro⟩

theorem seat93_4437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 11 (tr a (-2,4)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,4)) (t:=(4,6)) (children:=[(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_11 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_12 fit),
    True.intro⟩

theorem seat93_4444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4361 fit),
    True.intro⟩

theorem seat93_4464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 11 (tr a (-6,0)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,1)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4457 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4462 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4463 fit),
    True.intro⟩

theorem seat93_4470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 11 (tr a (-8,0)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_4485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,4⟩) :
    Win n 11 (tr a (-7,3)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3854 fit),
    True.intro⟩

theorem seat93_4487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 11 (tr a (-9,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4361 fit),
    True.intro⟩

theorem seat93_4490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2576 fit),
    True.intro⟩

theorem seat93_4494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4356 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4492 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4493 fit),
    True.intro⟩

theorem seat93_4498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 11 (tr a (-9,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4359 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4493 fit),
    True.intro⟩

theorem seat93_4521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 11 (tr a (-8,2)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4361 fit),
    True.intro⟩

theorem seat93_4522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 11 (tr a (-6,1)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3882 fit),
    True.intro⟩

theorem seat93_4527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 11 (tr a (-2,3)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,3)) (t:=(2,6)) (children:=[(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4525 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4526 fit),
    True.intro⟩

theorem seat93_4531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 11 (tr a (-7,1)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4356 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4492 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4493 fit),
    True.intro⟩

theorem seat93_4533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 11 (tr a (-7,0)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3882 fit),
    True.intro⟩

theorem seat93_4548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 11 (tr a (-7,3)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4544 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4547 fit),
    True.intro⟩

theorem seat93_4556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 11 (tr a (-8,1)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3978 fit),
    True.intro⟩

theorem seat93_4591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3489 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3491 fit),
    True.intro⟩

theorem seat93_4592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1992 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1995 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1997 fit),
    True.intro⟩

theorem seat93_4596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-7,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4593 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4595 fit),
    True.intro⟩

theorem seat93_4604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-8,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4603 fit),
    True.intro⟩

theorem seat93_4607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-7,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2677 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2683 fit),
    True.intro⟩

theorem seat93_4616 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-7,7)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4608 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4609 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4615 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2044 fit),
    True.intro⟩

theorem seat93_4623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-7,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4593 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4595 fit),
    True.intro⟩

theorem seat93_4624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-7,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3516 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3517 fit),
    True.intro⟩

theorem seat93_4629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-9,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4625 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3517 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4628 fit),
    True.intro⟩

theorem seat93_4631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-6,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3516 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3517 fit),
    True.intro⟩

theorem seat93_4634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-6,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4632 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4633 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2631 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3745 fit),
    True.intro⟩

theorem seat93_4635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-8,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-7,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3748 fit),
    True.intro⟩

theorem seat93_4640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,11⟩) :
    Win n 11 (tr a (-9,8)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4639 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3748 fit),
    True.intro⟩

theorem seat93_4645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-8,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2201 fit),
    True.intro⟩

theorem seat93_4652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-10,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,7)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4647 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4651 fit),
    True.intro⟩

theorem seat93_4659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,12⟩) :
    Win n 11 (tr a (-9,8)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4655 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4656 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4658 fit),
    True.intro⟩

theorem seat93_4660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 11 (tr a (-9,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2143 fit),
    True.intro⟩

theorem seat93_4663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 11 (tr a (-10,8)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,7)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3624 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2143 fit),
    True.intro⟩

theorem seat93_4687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4686 fit),
    True.intro⟩

theorem seat93_4688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3024 fit),
    True.intro⟩

theorem seat93_4693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4689 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4691 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4692 fit),
    True.intro⟩

theorem seat93_4694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2808 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2810 fit),
    True.intro⟩

theorem seat93_4697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2745 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3024 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2746 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4696 fit),
    True.intro⟩

theorem seat93_4714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (-1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4706 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4713 fit),
    True.intro⟩

theorem seat93_4715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4689 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4691 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4692 fit),
    True.intro⟩

#print axioms seat93_4715

end OMA.S_oeis_a225551.SolUpper93
