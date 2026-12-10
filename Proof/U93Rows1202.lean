import U92Receivers
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U93Rows1100
import U93Rows1101
import U93Rows1102
import U93Rows1103

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 12 (tr a (-8,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4362 fit),
    True.intro⟩

theorem seat93_4366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,2)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4364 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3866 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4365 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4362 fit),
    True.intro⟩

theorem seat93_4382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 12 (tr a (-5,2)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,3)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1643 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4380 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4381 fit),
    True.intro⟩

theorem seat93_4383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 12 (tr a (-7,2)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4362 fit),
    True.intro⟩

theorem seat93_4386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 12 (tr a (-7,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4362 fit),
    True.intro⟩

theorem seat93_4389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,1)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3989 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4387 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4388 fit),
    True.intro⟩

theorem seat93_4436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 12 (tr a (-4,3)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,3)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1643 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4380 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4381 fit),
    True.intro⟩

theorem seat93_4442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 12 (tr a (-7,2)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4362 fit),
    True.intro⟩

theorem seat93_4471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 12 (tr a (-8,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4470 fit),
    True.intro⟩

theorem seat93_4475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,1)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,0)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4472 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4473 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4474 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4470 fit),
    True.intro⟩

theorem seat93_4488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-8,3)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,3)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4484 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4486 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4487 fit),
    True.intro⟩

theorem seat93_4499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 12 (tr a (-10,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4494 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4498 fit),
    True.intro⟩

theorem seat93_4528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 12 (tr a (-4,2)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,3)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4524 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3824 fit),
    True.intro⟩

theorem seat93_4529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 12 (tr a (-6,2)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3825 fit),
    True.intro⟩

theorem seat93_4532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 12 (tr a (-7,1)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3937 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3938 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3979 fit),
    True.intro⟩

theorem seat93_4535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,1)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,0)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4473 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4533 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4534 fit),
    True.intro⟩

theorem seat93_4549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-7,3)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2577 fit),
    True.intro⟩

theorem seat93_4597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4591 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4596 fit),
    True.intro⟩

theorem seat93_4598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2002 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2014 fit),
    True.intro⟩

theorem seat93_4617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,12⟩) :
    Win n 12 (tr a (-9,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4607 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4616 fit),
    True.intro⟩

theorem seat93_4630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-8,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4623 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4629 fit),
    True.intro⟩

theorem seat93_4636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-8,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-7,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4634 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4635 fit),
    True.intro⟩

theorem seat93_4641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,12⟩) :
    Win n 12 (tr a (-10,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4637 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4635 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4640 fit),
    True.intro⟩

theorem seat93_4653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,12⟩) :
    Win n 12 (tr a (-9,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4644 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4652 fit),
    True.intro⟩

theorem seat93_4664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,12⟩) :
    Win n 12 (tr a (-10,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4659 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4663 fit),
    True.intro⟩

theorem seat93_4682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (0,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3045 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3047 fit),
    True.intro⟩

theorem seat93_4683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3096 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3097 fit),
    True.intro⟩

theorem seat93_4698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4687 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4697 fit),
    True.intro⟩

theorem seat93_4699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4697 fit),
    True.intro⟩

theorem seat93_4701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4697 fit),
    True.intro⟩

theorem seat93_4702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_4717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4716 fit),
    True.intro⟩

theorem seat93_4727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4715 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2773 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4722 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4726 fit),
    True.intro⟩

theorem seat93_4728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4726 fit),
    True.intro⟩

theorem seat93_4737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4736 fit),
    True.intro⟩

theorem seat93_4738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4726 fit),
    True.intro⟩

theorem seat93_4739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_4758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4755 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4757 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3545 fit),
    True.intro⟩

theorem seat93_4760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1370 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1421 fit),
    True.intro⟩

theorem seat93_4761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-6,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3518 fit),
    True.intro⟩

theorem seat93_4765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 12 (tr a (-6,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4764 fit),
    True.intro⟩

theorem seat93_4799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,10⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2994 fit),
    True.intro⟩

theorem seat93_4813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4800 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4803 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2820 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4808 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4812 fit),
    True.intro⟩

theorem seat93_4814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4803 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2811 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4812 fit),
    True.intro⟩

theorem seat93_4819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,11⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4816 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4818 fit),
    True.intro⟩

theorem seat93_4820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4803 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2811 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4812 fit),
    True.intro⟩

theorem seat93_4821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_4915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-3,11)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4905 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4906 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4912 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4913 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4914 fit),
    True.intro⟩

theorem seat93_4918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2963 fit),
    True.intro⟩

theorem seat93_4924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_247 fit),
    True.intro⟩

theorem seat93_4927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-2,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_4934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,11)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4913 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4914 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4912 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4906 fit),
    True.intro⟩

theorem seat93_4958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 12 (tr a (-1,7)) (tr a (4,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_5024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3064 fit),
    True.intro⟩

theorem seat93_5028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5027 fit),
    True.intro⟩

theorem seat93_5038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 12 (tr a (0,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5034 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5037 fit),
    True.intro⟩

theorem seat93_5048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5039 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5040 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5046 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5047 fit),
    True.intro⟩

theorem seat93_5049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5040 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5046 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5047 fit),
    True.intro⟩

theorem seat93_5054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5053 fit),
    True.intro⟩

theorem seat93_5059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5058 fit),
    True.intro⟩

theorem seat93_5074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1583 fit),
    True.intro⟩

theorem seat93_5075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5040 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5046 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5047 fit),
    True.intro⟩

theorem seat93_5076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3374 fit),
    True.intro⟩

theorem seat93_5078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5034 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5037 fit),
    True.intro⟩

theorem seat93_5079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (0,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3357 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3358 fit),
    True.intro⟩

theorem seat93_5085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-2,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5084 fit),
    True.intro⟩

theorem seat93_5088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1583 fit),
    True.intro⟩

theorem seat93_5093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5089 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3096 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5092 fit),
    True.intro⟩

theorem seat93_5094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3411 fit),
    True.intro⟩

theorem seat93_5097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_5103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5027 fit),
    True.intro⟩

theorem seat93_5104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3373 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    True.intro⟩

theorem seat93_5105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1603 fit),
    True.intro⟩

theorem seat93_5114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5112 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3358 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3357 fit),
    True.intro⟩

theorem seat93_5115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3358 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3357 fit),
    True.intro⟩

theorem seat93_5119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3350 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5118 fit),
    True.intro⟩

theorem seat93_5123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,12⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5089 fit),
    True.intro⟩

theorem seat93_5126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 12 (tr a (-3,10)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5089 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3097 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5092 fit),
    True.intro⟩

theorem seat93_5127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-3,10)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5089 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3096 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5092 fit),
    True.intro⟩

theorem seat93_5147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3350 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5118 fit),
    True.intro⟩

theorem seat93_5154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-3,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-3,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5153 fit),
    True.intro⟩

theorem seat93_5158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3123 fit),
    True.intro⟩

theorem seat93_5160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5159 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3310 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3311 fit),
    True.intro⟩

theorem seat93_5259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,15⟩) :
    Win n 12 (tr a (0,10)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5216 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5257 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5258 fit),
    True.intro⟩

theorem seat93_5286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (0,10)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5284 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5285 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    True.intro⟩

theorem seat93_5287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-2,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3123 fit),
    True.intro⟩

theorem seat93_5305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5304 fit),
    True.intro⟩

theorem seat93_5310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1875 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5309 fit),
    True.intro⟩

theorem seat93_5332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5331 fit),
    True.intro⟩

theorem seat93_5333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_5334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3373 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    True.intro⟩

theorem seat93_5368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 12 (tr a (-1,11)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-1,11)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5367 fit),
    True.intro⟩

theorem seat93_5369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,15⟩) :
    Win n 12 (tr a (-1,11)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5258 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5257 fit),
    True.intro⟩

theorem seat93_5375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5373 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5026 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5285 fit),
    True.intro⟩

theorem seat93_5376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5285 fit),
    True.intro⟩

theorem seat93_5377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3064 fit),
    True.intro⟩

theorem seat93_5380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,15⟩) :
    Win n 12 (tr a (-1,11)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(0,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5216 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5257 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5258 fit),
    True.intro⟩

theorem seat93_5387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (0,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3064 fit),
    True.intro⟩

theorem seat93_5391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3357 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5390 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5304 fit),
    True.intro⟩

theorem seat93_5392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-2,10)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5304 fit),
    True.intro⟩

theorem seat93_5403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-3,11)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5402 fit),
    True.intro⟩

theorem seat93_5417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3058 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5046 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5415 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5416 fit),
    True.intro⟩

theorem seat93_5418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5331 fit),
    True.intro⟩

theorem seat93_5428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-2,10)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5402 fit),
    True.intro⟩

theorem seat93_5431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,15⟩) :
    Win n 12 (tr a (-2,10)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5429 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5430 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1855 fit),
    True.intro⟩

theorem seat93_5432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-3,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-3,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5153 fit),
    True.intro⟩

theorem seat93_5433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-4,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1862 fit),
    True.intro⟩

theorem seat93_5443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,15⟩) :
    Win n 12 (tr a (-5,11)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-4,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5442 fit),
    True.intro⟩

theorem seat93_5468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5459 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5467 fit),
    True.intro⟩

theorem seat93_5469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5467 fit),
    True.intro⟩

theorem seat93_5471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5467 fit),
    True.intro⟩

theorem seat93_5472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_5481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,15⟩) :
    Win n 12 (tr a (-1,9)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5429 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5430 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1855 fit),
    True.intro⟩

theorem seat93_5482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5306 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1875 fit),
    True.intro⟩

theorem seat93_5495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (0,8)) (tr a (6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5306 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1875 fit),
    True.intro⟩

theorem seat93_5501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 12 (tr a (0,8)) (tr a (6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(6,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5496 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5500 fit),
    True.intro⟩

theorem seat93_5511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-2,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-2,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5080 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5084 fit),
    True.intro⟩

theorem seat93_5512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-2,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5027 fit),
    True.intro⟩

theorem seat93_5521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-4,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-4,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5513 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5515 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5520 fit),
    True.intro⟩

theorem seat93_5525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_5527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-2,9)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3188 fit),
    True.intro⟩

theorem seat93_5529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3481 fit),
    True.intro⟩

theorem seat93_5537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3481 fit),
    True.intro⟩

theorem seat93_5546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3492 fit),
    True.intro⟩

theorem seat93_5547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-4,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_5558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5553 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5556 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4591 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5557 fit),
    True.intro⟩

theorem seat93_5565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5564 fit),
    True.intro⟩

theorem seat93_5566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3242 fit),
    True.intro⟩

theorem seat93_5567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1889 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1887 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1899 fit),
    True.intro⟩

theorem seat93_5568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

#print axioms seat93_5568

end OMA.S_oeis_a225551.SolUpper93
