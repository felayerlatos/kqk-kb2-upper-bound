import U92Receivers
import U93Rows0501
import U93Rows0601
import U93Rows0602
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0703
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0803

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 9 (tr a (-8,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2432 fit),
    True.intro⟩

theorem seat93_4350 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-6,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1697 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_433 fit),
    True.intro⟩

theorem seat93_4355 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 9 (tr a (-5,1)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3868 fit),
    True.intro⟩

theorem seat93_4357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3961 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3963 fit),
    True.intro⟩

theorem seat93_4359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3987 fit),
    True.intro⟩

theorem seat93_4360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3974 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3975 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3976 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3963 fit),
    True.intro⟩

theorem seat93_4364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 9 (tr a (-7,2)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2569 fit),
    True.intro⟩

theorem seat93_4365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 9 (tr a (-8,2)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3852 fit),
    True.intro⟩

theorem seat93_4379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-4,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1649 fit),
    True.intro⟩

theorem seat93_4446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3987 fit),
    True.intro⟩

theorem seat93_4451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4447 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4448 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    True.intro⟩

theorem seat93_4454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,3⟩) :
    Win n 9 (tr a (-9,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4453 fit),
    True.intro⟩

theorem seat93_4456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-6,0)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3961 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3963 fit),
    True.intro⟩

theorem seat93_4461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,5⟩) :
    Win n 9 (tr a (-2,2)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,2)) (t:=(2,5)) (children:=[(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4460 fit),
    True.intro⟩

theorem seat93_4466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3933 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3943 fit),
    True.intro⟩

theorem seat93_4472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 9 (tr a (-7,0)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3972 fit),
    True.intro⟩

theorem seat93_4474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 9 (tr a (-8,0)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4453 fit),
    True.intro⟩

theorem seat93_4480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2532 fit),
    True.intro⟩

theorem seat93_4483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 9 (tr a (-7,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2532 fit),
    True.intro⟩

theorem seat93_4491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3852 fit),
    True.intro⟩

theorem seat93_4492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2535 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2560 fit),
    True.intro⟩

theorem seat93_4497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,1)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_4496 fit),
    True.intro⟩

theorem seat93_4524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 9 (tr a (-2,3)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,3)) (t:=(4,5)) (children:=[(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2456 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2457 fit),
    True.intro⟩

theorem seat93_4593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-6,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3490 fit),
    True.intro⟩

theorem seat93_4595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-8,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2156 fit),
    True.intro⟩

theorem seat93_4608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-6,7)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1975 fit),
    True.intro⟩

theorem seat93_4628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-8,8)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4627 fit),
    True.intro⟩

theorem seat93_4639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,10⟩) :
    Win n 9 (tr a (-8,7)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,7)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2030 fit),
    True.intro⟩

theorem seat93_4650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,7⟩) :
    Win n 9 (tr a (-10,7)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4649 fit),
    True.intro⟩

theorem seat93_4657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-9,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2681 fit),
    True.intro⟩

theorem seat93_4685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3094 fit),
    True.intro⟩

theorem seat93_4689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3094 fit),
    True.intro⟩

theorem seat93_4691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-4,8)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4690 fit),
    True.intro⟩

theorem seat93_4709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4708 fit),
    True.intro⟩

theorem seat93_4712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2767 fit),
    True.intro⟩

theorem seat93_4718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-4,8)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4690 fit),
    True.intro⟩

theorem seat93_4720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-6,8)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4719 fit),
    True.intro⟩

theorem seat93_4730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_996 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1004 fit),
    True.intro⟩

theorem seat93_4731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    True.intro⟩

theorem seat93_4752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-4,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3389 fit),
    True.intro⟩

theorem seat93_4801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 9 (tr a (0,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_727 fit),
    True.intro⟩

theorem seat93_4804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2991 fit),
    True.intro⟩

theorem seat93_4806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,8)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4805 fit),
    True.intro⟩

theorem seat93_4891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-3,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-3,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4848 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4849 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4890 fit),
    True.intro⟩

theorem seat93_4901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4893 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4894 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4899 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4900 fit),
    True.intro⟩

theorem seat93_4903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (1,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(1,11)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4895 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4899 fit),
    True.intro⟩

theorem seat93_4907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-4,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_682 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_683 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_692 fit),
    True.intro⟩

theorem seat93_4909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(3,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4889 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4890 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4848 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4849 fit),
    True.intro⟩

theorem seat93_4910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4893 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4894 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4899 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4900 fit),
    True.intro⟩

theorem seat93_4911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_101 fit),
    True.intro⟩

theorem seat93_4920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-2,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-2,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4899 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4900 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4894 fit),
    True.intro⟩

theorem seat93_4922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(1,11)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4895 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4899 fit),
    True.intro⟩

theorem seat93_4937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_4938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_101 fit),
    True.intro⟩

theorem seat93_4954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 9 (tr a (0,6)) (tr a (4,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(4,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4949 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4950 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4952 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4953 fit),
    True.intro⟩

theorem seat93_4955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(3,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4889 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4890 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4848 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4849 fit),
    True.intro⟩

theorem seat93_4965 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (5,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(5,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4960 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4961 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4963 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4964 fit),
    True.intro⟩

theorem seat93_4967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,11⟩) :
    Win n 9 (tr a (0,6)) (tr a (6,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    True.intro⟩

theorem seat93_4990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-7,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-7,11)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4970 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4971 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4989 fit),
    True.intro⟩

theorem seat93_5032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-1,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3267 fit),
    True.intro⟩

theorem seat93_5036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (0,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3267 fit),
    True.intro⟩

theorem seat93_5039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_5041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_5045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5043 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5044 fit),
    True.intro⟩

theorem seat93_5051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_5056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-5,9)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_5083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-2,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3472 fit),
    True.intro⟩

theorem seat93_5090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4708 fit),
    True.intro⟩

theorem seat93_5112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    True.intro⟩

theorem seat93_5116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,9,10⟩) :
    Win n 9 (tr a (-1,10)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5031 fit),
    True.intro⟩

theorem seat93_5121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3267 fit),
    True.intro⟩

theorem seat93_5124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-4,9)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3186 fit),
    True.intro⟩

theorem seat93_5149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3267 fit),
    True.intro⟩

theorem seat93_5152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-3,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3363 fit),
    True.intro⟩

theorem seat93_5214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (0,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_5217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-2,9)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    True.intro⟩

theorem seat93_5221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1772 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5220 fit),
    True.intro⟩

theorem seat93_5255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,15⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1739 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5254 fit),
    True.intro⟩

theorem seat93_5262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3269 fit),
    True.intro⟩

theorem seat93_5265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 9 (tr a (0,7)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3302 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3305 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1188 fit),
    True.intro⟩

theorem seat93_5278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-7,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5267 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1929 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1930 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5268 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5277 fit),
    True.intro⟩

theorem seat93_5280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1929 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1930 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5277 fit),
    True.intro⟩

theorem seat93_5282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (0,7)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3272 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3291 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1232 fit),
    True.intro⟩

theorem seat93_5290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5289 fit),
    True.intro⟩

theorem seat93_5299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-7,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3300 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1741 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3301 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5298 fit),
    True.intro⟩

theorem seat93_5300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1741 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3302 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5298 fit),
    True.intro⟩

theorem seat93_5324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-7,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3315 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5320 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5323 fit),
    True.intro⟩

theorem seat93_5325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5320 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5323 fit),
    True.intro⟩

theorem seat93_5364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,9,10⟩) :
    Win n 9 (tr a (-1,10)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5363 fit),
    True.intro⟩

theorem seat93_5365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (-1,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_5373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_5381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 9 (tr a (0,10)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5363 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    True.intro⟩

theorem seat93_5382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (-2,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    True.intro⟩

theorem seat93_5389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_5405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 9 (tr a (-2,10)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_5406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (-4,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_5414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5413 fit),
    True.intro⟩

theorem seat93_5437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_5439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-2,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3363 fit),
    True.intro⟩

theorem seat93_5446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 9 (tr a (-4,10)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_5447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (-6,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_5456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,11⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1083 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1081 fit),
    True.intro⟩

theorem seat93_5457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4708 fit),
    True.intro⟩

theorem seat93_5461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-4,8)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3094 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5460 fit),
    True.intro⟩

theorem seat93_5514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3472 fit),
    True.intro⟩

theorem seat93_5519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-4,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5517 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5518 fit),
    True.intro⟩

theorem seat93_5548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5517 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5518 fit),
    True.intro⟩

theorem seat93_5550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (-1,8)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3272 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3291 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1232 fit),
    True.intro⟩

theorem seat93_5610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-6,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5608 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5609 fit),
    True.intro⟩

theorem seat93_5665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-5,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3389 fit),
    True.intro⟩

theorem seat93_5672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_5674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,15⟩) :
    Win n 9 (tr a (-1,8)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5224 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5254 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1739 fit),
    True.intro⟩

theorem seat93_5683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 9 (tr a (-6,10)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2055 fit),
    True.intro⟩

theorem seat93_5684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (-8,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2055 fit),
    True.intro⟩

theorem seat93_5697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-7,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3535 fit),
    True.intro⟩

theorem seat93_5727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-6,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3535 fit),
    True.intro⟩

theorem seat93_5730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 9 (tr a (-4,8)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1405 fit),
    True.intro⟩

theorem seat93_5737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-9,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3580 fit),
    True.intro⟩

theorem seat93_5758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,15⟩) :
    Win n 9 (tr a (0,7)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5224 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5254 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1739 fit),
    True.intro⟩

theorem seat93_5759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,13⟩) :
    Win n 9 (tr a (0,7)) (tr a (7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5271 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5277 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1930 fit),
    True.intro⟩

theorem seat93_5767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 9 (tr a (-5,9)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2055 fit),
    True.intro⟩

theorem seat93_5771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,15⟩) :
    Win n 9 (tr a (-3,8)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5769 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1948 fit),
    True.intro⟩

theorem seat93_5779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 9 (tr a (-7,10)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,9)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2156 fit),
    True.intro⟩

theorem seat93_5780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 9 (tr a (-9,10)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2156 fit),
    True.intro⟩

theorem seat93_5814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,15⟩) :
    Win n 9 (tr a (-2,7)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5769 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1948 fit),
    True.intro⟩

theorem seat93_5817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,15⟩) :
    Win n 9 (tr a (-2,7)) (tr a (7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5815 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1970 fit),
    True.intro⟩

theorem seat93_5818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 9 (tr a (-3,7)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1405 fit),
    True.intro⟩

theorem seat93_5829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-9,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4627 fit),
    True.intro⟩

theorem seat93_5905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 9 (tr a (-8,10)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5904 fit),
    True.intro⟩

theorem seat93_5907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-7,9)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,9)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5904 fit),
    True.intro⟩

#print axioms seat93_5907

end OMA.S_oeis_a225551.SolUpper93
