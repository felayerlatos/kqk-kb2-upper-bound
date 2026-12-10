import U92Receivers
import U93Rows0400
import U93Rows0401
import U93Rows0500
import U93Rows0501

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_3843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 6 (tr a (-5,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_3846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,3⟩) :
    Win n 6 (tr a (-6,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_3851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 6 (tr a (-6,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2520 fit),
    True.intro⟩

theorem seat93_3858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 6 (tr a (-4,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_3861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,2⟩) :
    Win n 6 (tr a (-6,1)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2520 fit),
    True.intro⟩

theorem seat93_3862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 6 (tr a (-6,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2548 fit),
    True.intro⟩

theorem seat93_3933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 6 (tr a (-6,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2548 fit),
    True.intro⟩

theorem seat93_3941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,2⟩) :
    Win n 6 (tr a (-6,0)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2548 fit),
    True.intro⟩

theorem seat93_3948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-4,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3947 fit),
    True.intro⟩

theorem seat93_3949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 6 (tr a (-4,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_3952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-4,0)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2494 fit),
    True.intro⟩

theorem seat93_3954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 6 (tr a (-1,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,2)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_116 fit),
    True.intro⟩

theorem seat93_3966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 6 (tr a (-6,0)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2548 fit),
    True.intro⟩

theorem seat93_3974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 6 (tr a (-6,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2548 fit),
    True.intro⟩

theorem seat93_3981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 6 (tr a (-6,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-6,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2520 fit),
    True.intro⟩

theorem seat93_3997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 6 (tr a (-5,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2379 fit),
    True.intro⟩

theorem seat93_4460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_12 fit),
    True.intro⟩

theorem seat93_4481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 6 (tr a (-5,2)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_370 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3836 fit),
    True.intro⟩

theorem seat93_4610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-5,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_4612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 6 (tr a (-5,6)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat93_4749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4748 fit),
    True.intro⟩

theorem seat93_4860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-4,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2243 fit),
    True.intro⟩

theorem seat93_4875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_249 fit),
    True.intro⟩

theorem seat93_4878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_23 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    True.intro⟩

theorem seat93_4888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-5,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_191 fit),
    True.intro⟩

theorem seat93_4897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,11⟩) :
    Win n 6 (tr a (0,4)) (tr a (2,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_337 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_4940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2243 fit),
    True.intro⟩

theorem seat93_4948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-6,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_176 fit),
    True.intro⟩

theorem seat93_4968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1617 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_560 fit),
    True.intro⟩

theorem seat93_4979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,11⟩) :
    Win n 6 (tr a (-1,4)) (tr a (7,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_191 fit),
    True.intro⟩

theorem seat93_5225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1395 fit),
    True.intro⟩

theorem seat93_5226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 6 (tr a (-2,6)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_675 fit),
    True.intro⟩

theorem seat93_5230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,5)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5229 fit),
    True.intro⟩

theorem seat93_5231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,13⟩) :
    Win n 6 (tr a (-1,5)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1728 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1736 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1726 fit),
    True.intro⟩

theorem seat93_5234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,5)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5233 fit),
    True.intro⟩

theorem seat93_5252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,15⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-9,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-9,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_5235 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5236 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,9,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_5237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_5238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5251 fit),
    True.intro⟩

theorem seat93_5267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 6 (tr a (-1,6)) (tr a (6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat93_5268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,6⟩) :
    Win n 6 (tr a (0,6)) (tr a (7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_733 fit),
    True.intro⟩

theorem seat93_5293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 6 (tr a (-3,6)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat93_5318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 6 (tr a (-4,6)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat93_5361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5360 fit),
    True.intro⟩

theorem seat93_5606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 6 (tr a (0,7)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1395 fit),
    True.intro⟩

theorem seat93_5680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 6 (tr a (0,7)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2152 fit),
    True.intro⟩

theorem seat93_5694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1395 fit),
    True.intro⟩

theorem seat93_5734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 6 (tr a (-3,7)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5733 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2071 fit),
    True.intro⟩

theorem seat93_5776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 6 (tr a (-1,7)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,6)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2152 fit),
    True.intro⟩

theorem seat93_5901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 6 (tr a (-2,7)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5900 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2007 fit),
    True.intro⟩

theorem seat93_5910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,6⟩) :
    Win n 6 (tr a (-1,6)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5900 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2007 fit),
    True.intro⟩

theorem seat93_5912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 6 (tr a (-2,6)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,6)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1277 fit),
    True.intro⟩

theorem seat93_6382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 6 (tr a (-5,1)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2546 fit),
    True.intro⟩

theorem seat93_6549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 6 (tr a (-5,0)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2546 fit),
    True.intro⟩

#print axioms seat93_6549

end OMA.S_oeis_a225551.SolUpper93
