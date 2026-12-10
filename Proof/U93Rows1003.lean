import U92Receivers
import U93Rows0602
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

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 10 (tr a (-3,4)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4053 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4056 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4058 fit),
    True.intro⟩

theorem seat93_4060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 10 (tr a (-3,4)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_28 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_326 fit),
    True.intro⟩

theorem seat93_4275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 10 (tr a (-8,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2433 fit),
    True.intro⟩

theorem seat93_4349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 10 (tr a (-8,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3853 fit),
    True.intro⟩

theorem seat93_4352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3833 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3865 fit),
    True.intro⟩

theorem seat93_4358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4357 fit),
    True.intro⟩

theorem seat93_4361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4359 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4357 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4360 fit),
    True.intro⟩

theorem seat93_4378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 10 (tr a (-5,2)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3907 fit),
    True.intro⟩

theorem seat93_4388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 10 (tr a (-8,1)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4359 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4357 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4360 fit),
    True.intro⟩

theorem seat93_4455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 10 (tr a (-8,1)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4454 fit),
    True.intro⟩

theorem seat93_4462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 10 (tr a (-4,1)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,2)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4458 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4461 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3906 fit),
    True.intro⟩

theorem seat93_4463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 10 (tr a (-6,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3907 fit),
    True.intro⟩

theorem seat93_4467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,0)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4466 fit),
    True.intro⟩

theorem seat93_4468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,0)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,0)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3959 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3960 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3964 fit),
    True.intro⟩

theorem seat93_4469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3973 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3964 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3977 fit),
    True.intro⟩

theorem seat93_4473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 10 (tr a (-7,0)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4466 fit),
    True.intro⟩

theorem seat93_4484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,3)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2396 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4480 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4483 fit),
    True.intro⟩

theorem seat93_4486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 10 (tr a (-8,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3853 fit),
    True.intro⟩

theorem seat93_4493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 10 (tr a (-8,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4454 fit),
    True.intro⟩

theorem seat93_4523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 10 (tr a (-4,2)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,2)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3872 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2467 fit),
    True.intro⟩

theorem seat93_4525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 10 (tr a (-1,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_9 fit),
    True.intro⟩

theorem seat93_4534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 10 (tr a (-8,0)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3973 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3964 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3977 fit),
    True.intro⟩

theorem seat93_4544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 10 (tr a (-6,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3907 fit),
    True.intro⟩

theorem seat93_4547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 10 (tr a (-7,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,2)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4545 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2460 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4546 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3907 fit),
    True.intro⟩

theorem seat93_4594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-6,9)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3234 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2004 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3236 fit),
    True.intro⟩

theorem seat93_4599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-6,8)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2004 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2005 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2011 fit),
    True.intro⟩

theorem seat93_4603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-7,8)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4600 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2020 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4602 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_4609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-6,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1934 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2630 fit),
    True.intro⟩

theorem seat93_4615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-7,7)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,6)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4610 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2036 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2043 fit),
    True.intro⟩

theorem seat93_4632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-4,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1934 fit),
    True.intro⟩

theorem seat93_4633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_4637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-8,8)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2682 fit),
    True.intro⟩

theorem seat93_4644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-8,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2682 fit),
    True.intro⟩

theorem seat93_4647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 10 (tr a (-8,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_853 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_885 fit),
    True.intro⟩

theorem seat93_4651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 10 (tr a (-9,7)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4648 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4650 fit),
    True.intro⟩

theorem seat93_4656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-8,8)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2682 fit),
    True.intro⟩

theorem seat93_4658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 10 (tr a (-10,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4657 fit),
    True.intro⟩

theorem seat93_4662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 10 (tr a (-9,7)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3628 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2137 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2142 fit),
    True.intro⟩

theorem seat93_4686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1594 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1597 fit),
    True.intro⟩

theorem seat93_4692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-4,8)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1908 fit),
    True.intro⟩

theorem seat93_4695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1367 fit),
    True.intro⟩

theorem seat93_4696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_4713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4711 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4712 fit),
    True.intro⟩

theorem seat93_4721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-6,8)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2004 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2005 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2011 fit),
    True.intro⟩

theorem seat93_4724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1393 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1408 fit),
    True.intro⟩

theorem seat93_4725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_4734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4730 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4733 fit),
    True.intro⟩

theorem seat93_4754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-4,9)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4753 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3455 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    True.intro⟩

theorem seat93_4756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-3,8)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4753 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3455 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    True.intro⟩

theorem seat93_4802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_4807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1801 fit),
    True.intro⟩

theorem seat93_4810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1916 fit),
    True.intro⟩

theorem seat93_4811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_4816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_4892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-3,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    True.intro⟩

theorem seat93_4904 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (1,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1038 fit),
    True.intro⟩

theorem seat93_4908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-4,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1550 fit),
    True.intro⟩

theorem seat93_4921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-2,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_4956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (3,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    True.intro⟩

theorem seat93_4966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (5,11)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    True.intro⟩

theorem seat93_5033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-2,10)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5032 fit),
    True.intro⟩

theorem seat93_5037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-1,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5036 fit),
    True.intro⟩

theorem seat93_5042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5041 fit),
    True.intro⟩

theorem seat93_5052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-2,9)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5041 fit),
    True.intro⟩

theorem seat93_5055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-2,9)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5041 fit),
    True.intro⟩

theorem seat93_5057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-4,9)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-4,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5056 fit),
    True.intro⟩

theorem seat93_5080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-1,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5036 fit),
    True.intro⟩

theorem seat93_5084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-3,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-3,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5083 fit),
    True.intro⟩

theorem seat93_5113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3088 fit),
    True.intro⟩

theorem seat93_5117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (0,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5116 fit),
    True.intro⟩

theorem seat93_5118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-2,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5032 fit),
    True.intro⟩

theorem seat93_5122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3088 fit),
    True.intro⟩

theorem seat93_5125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-3,9)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-3,9)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5124 fit),
    True.intro⟩

theorem seat93_5148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-2,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5032 fit),
    True.intro⟩

theorem seat93_5153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-4,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-4,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5152 fit),
    True.intro⟩

theorem seat93_5215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-2,10)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5032 fit),
    True.intro⟩

theorem seat93_5218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,9)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5217 fit),
    True.intro⟩

theorem seat93_5256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,15⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1778 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5255 fit),
    True.intro⟩

theorem seat93_5281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,13⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5263 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1994 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5264 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5265 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5280 fit),
    True.intro⟩

theorem seat93_5283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,13⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1994 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5282 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5280 fit),
    True.intro⟩

theorem seat93_5301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3297 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1781 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3298 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5300 fit),
    True.intro⟩

theorem seat93_5302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1781 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5300 fit),
    True.intro⟩

theorem seat93_5307 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1582 fit),
    True.intro⟩

theorem seat93_5308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_5326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3054 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1851 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3370 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5325 fit),
    True.intro⟩

theorem seat93_5327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1851 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3320 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5325 fit),
    True.intro⟩

theorem seat93_5329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1601 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1602 fit),
    True.intro⟩

theorem seat93_5330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_5366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (-1,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5365 fit),
    True.intro⟩

theorem seat93_5370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (0,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5365 fit),
    True.intro⟩

theorem seat93_5374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,9)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3345 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3346 fit),
    True.intro⟩

theorem seat93_5383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (-2,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5382 fit),
    True.intro⟩

theorem seat93_5390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 10 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,9)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5388 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5389 fit),
    True.intro⟩

theorem seat93_5400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 10 (tr a (-1,10)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5382 fit),
    True.intro⟩

theorem seat93_5407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (-4,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-3,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5406 fit),
    True.intro⟩

theorem seat93_5436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 10 (tr a (-3,10)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-3,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5406 fit),
    True.intro⟩

theorem seat93_5438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,15⟩) :
    Win n 10 (tr a (-1,9)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5221 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1778 fit),
    True.intro⟩

theorem seat93_5441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-4,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-4,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5152 fit),
    True.intro⟩

theorem seat93_5448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (-6,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-5,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5447 fit),
    True.intro⟩

theorem seat93_5458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1699 fit),
    True.intro⟩

theorem seat93_5462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-4,8)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1908 fit),
    True.intro⟩

theorem seat93_5465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1367 fit),
    True.intro⟩

theorem seat93_5466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_5513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-3,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-3,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5083 fit),
    True.intro⟩

theorem seat93_5520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-5,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-5,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5519 fit),
    True.intro⟩

theorem seat93_5551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-3,9)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5549 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    True.intro⟩

theorem seat93_5552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-5,9)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1908 fit),
    True.intro⟩

theorem seat93_5554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-2,8)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5549 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    True.intro⟩

theorem seat93_5555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 10 (tr a (-2,8)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5282 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5265 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1242 fit),
    True.intro⟩

theorem seat93_5561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1632 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1634 fit),
    True.intro⟩

theorem seat93_5562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_5584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 10 (tr a (0,10)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5365 fit),
    True.intro⟩

theorem seat93_5604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-5,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-5,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5519 fit),
    True.intro⟩

theorem seat93_5611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-7,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-7,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5610 fit),
    True.intro⟩

theorem seat93_5638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 10 (tr a (-1,7)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5282 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5265 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1242 fit),
    True.intro⟩

theorem seat93_5639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_5657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,15⟩) :
    Win n 10 (tr a (0,8)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5221 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1778 fit),
    True.intro⟩

theorem seat93_5658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,13⟩) :
    Win n 10 (tr a (0,8)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5278 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5282 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1994 fit),
    True.intro⟩

theorem seat93_5659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-1,8)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3384 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1697 fit),
    True.intro⟩

theorem seat93_5661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-2,9)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3384 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1697 fit),
    True.intro⟩

theorem seat93_5666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-6,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-6,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5665 fit),
    True.intro⟩

theorem seat93_5671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 10 (tr a (-5,10)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-5,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5447 fit),
    True.intro⟩

theorem seat93_5675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 10 (tr a (-3,9)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5673 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5674 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1880 fit),
    True.intro⟩

theorem seat93_5677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-6,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-6,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5665 fit),
    True.intro⟩

theorem seat93_5685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 10 (tr a (-8,11)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-7,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5683 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5684 fit),
    True.intro⟩

theorem seat93_5698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-8,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5697 fit),
    True.intro⟩

theorem seat93_5726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 10 (tr a (-8,10)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-8,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5697 fit),
    True.intro⟩

theorem seat93_5731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-6,9)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5728 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5730 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2070 fit),
    True.intro⟩

theorem seat93_5738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,10⟩) :
    Win n 10 (tr a (-10,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5737 fit),
    True.intro⟩

theorem seat93_5757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,15⟩) :
    Win n 10 (tr a (-2,8)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5673 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5674 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1880 fit),
    True.intro⟩

#print axioms seat93_5757

end OMA.S_oeis_a225551.SolUpper93
