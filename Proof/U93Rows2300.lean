import U92Receivers
import U93Rows1500
import U93Rows1501
import U93Rows1600
import U93Rows1700
import U93Rows1800
import U93Rows1900
import U93Rows1901
import U93Rows2000
import U93Rows2001
import U93Rows2100
import U93Rows2101
import U93Rows2200
import U93Rows2201

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 23 (tr a (-3,4)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-3,5)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_382 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_401 fit),
    True.intro⟩

theorem seat93_482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 23 (tr a (-1,6)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_481 fit),
    True.intro⟩

theorem seat93_515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 23 (tr a (-1,7)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_507 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_514 fit),
    True.intro⟩

theorem seat93_520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 23 (tr a (-1,7)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(6,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_519 fit),
    True.intro⟩

theorem seat93_527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 23 (tr a (0,8)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(3,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_504 fit),
    True.intro⟩

theorem seat93_535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 23 (tr a (-4,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_529 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_534 fit),
    True.intro⟩

theorem seat93_549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 23 (tr a (-5,7)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-4,6)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_545 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_546 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_547 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_548 fit),
    True.intro⟩

theorem seat93_563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 23 (tr a (-1,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_562 fit),
    True.intro⟩

theorem seat93_565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 23 (tr a (-3,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,8)) (t:=(3,11)) (children:=[(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_562 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_564 fit),
    True.intro⟩

theorem seat93_600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 23 (tr a (-6,6)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-5,5)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_592 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_598 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_599 fit),
    True.intro⟩

theorem seat93_646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,11⟩) :
    Win n 23 (tr a (-6,4)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-6,4)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_604 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_473 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_645 fit),
    True.intro⟩

theorem seat93_648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 23 (tr a (-5,5)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-4,6)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_545 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_546 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_547 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_548 fit),
    True.intro⟩

theorem seat93_2295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (0,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1458 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    True.intro⟩

theorem seat93_2302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-2,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2300 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2301 fit),
    True.intro⟩

theorem seat93_2721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 23 (tr a (-1,7)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(-4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2299 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2300 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2720 fit),
    True.intro⟩

theorem seat93_2800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_3647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(-5,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3641 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3646 fit),
    True.intro⟩

theorem seat93_3662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_3669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(5,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3667 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3668 fit),
    True.intro⟩

theorem seat93_3679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (-7,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(-7,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3678 fit),
    True.intro⟩

theorem seat93_3685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 23 (tr a (0,7)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2599 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3682 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3684 fit),
    True.intro⟩

theorem seat93_3686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-1,7)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2300 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2301 fit),
    True.intro⟩

theorem seat93_3687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_3691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,9)) (t:=(2,12)) (children:=[(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3690 fit),
    True.intro⟩

theorem seat93_3694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 23 (tr a (-1,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2599 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3682 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3684 fit),
    True.intro⟩

theorem seat93_3776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 23 (tr a (-3,7)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3775 fit),
    True.intro⟩

theorem seat93_3784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 23 (tr a (-2,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3782 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3727 fit),
    True.intro⟩

theorem seat93_3786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 23 (tr a (-4,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3775 fit),
    True.intro⟩

theorem seat93_4074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 23 (tr a (-2,4)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=22) (u:=(-2,4)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4073 fit),
    True.intro⟩

theorem seat93_4108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 23 (tr a (-3,5)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-3,5)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_382 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_401 fit),
    True.intro⟩

theorem seat93_4110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 23 (tr a (-1,7)) (tr a (7,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_507 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_514 fit),
    True.intro⟩

theorem seat93_4111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,11⟩) :
    Win n 23 (tr a (0,7)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_481 fit),
    True.intro⟩

theorem seat93_4112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 23 (tr a (0,7)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(6,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_519 fit),
    True.intro⟩

theorem seat93_4181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,13,13⟩) :
    Win n 23 (tr a (-1,6)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(-5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4167 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4180 fit),
    True.intro⟩

theorem seat93_4196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 23 (tr a (-1,7)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(-5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4195 fit),
    True.intro⟩

theorem seat93_4197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_4201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(-6,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4200 fit),
    True.intro⟩

theorem seat93_4208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(4,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4206 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4207 fit),
    True.intro⟩

theorem seat93_4211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (-7,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_4227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(6,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4226 fit),
    True.intro⟩

theorem seat93_4231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (-8,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(-8,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4230 fit),
    True.intro⟩

theorem seat93_4234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (0,7)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1458 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    True.intro⟩

theorem seat93_4236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-1,7)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4235 fit),
    True.intro⟩

theorem seat93_4237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_4240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,8)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(0,12)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2799 fit),
    True.intro⟩

theorem seat93_4249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (-4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(-4,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4241 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4248 fit),
    True.intro⟩

theorem seat93_4261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-3,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4167 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4260 fit),
    True.intro⟩

theorem seat93_4315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,10⟩) :
    Win n 23 (tr a (-6,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-5,5)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4308 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4314 fit),
    True.intro⟩

theorem seat93_4398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 23 (tr a (-5,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-5,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4397 fit),
    True.intro⟩

theorem seat93_4401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (-1,6)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4168 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4180 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4167 fit),
    True.intro⟩

theorem seat93_4565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,12⟩) :
    Win n 23 (tr a (-7,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-7,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4405 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4564 fit),
    True.intro⟩

theorem seat93_4673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 23 (tr a (-3,9)) (tr a (-7,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-3,9)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4577 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4672 fit),
    True.intro⟩

theorem seat93_4780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-1,9)) (tr a (-3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,10)) (t:=(-3,12)) (children:=[(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4779 fit),
    True.intro⟩

theorem seat93_4789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 23 (tr a (-3,9)) (tr a (-3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-3,9)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4577 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4672 fit),
    True.intro⟩

theorem seat93_5014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 23 (tr a (-2,11)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=22) (u:=(-2,12)) (t:=(2,13)) (children:=[(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5013 fit),
    True.intro⟩

theorem seat93_5021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 23 (tr a (-2,11)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=22) (u:=(-2,11)) (t:=(2,13)) (children:=[(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5020 fit),
    True.intro⟩

theorem seat93_5949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,15⟩) :
    Win n 23 (tr a (-4,11)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-4,11)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,10,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5948 fit),
    True.intro⟩

theorem seat93_5957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 23 (tr a (-3,11)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=22) (u:=(-2,11)) (t:=(2,13)) (children:=[(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5020 fit),
    True.intro⟩

theorem seat93_5975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,15⟩) :
    Win n 23 (tr a (-4,11)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-4,11)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,10,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5948 fit),
    True.intro⟩

theorem seat93_5986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-2,8)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,9)) (t:=(2,12)) (children:=[(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3690 fit),
    True.intro⟩

theorem seat93_6063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,15⟩) :
    Win n 23 (tr a (-4,11)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-4,11)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,10,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5948 fit),
    True.intro⟩

theorem seat93_6067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 23 (tr a (-1,10)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=22) (u:=(-2,11)) (t:=(2,13)) (children:=[(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5020 fit),
    True.intro⟩

theorem seat93_6078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-2,9)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,9)) (t:=(2,12)) (children:=[(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3690 fit),
    True.intro⟩

theorem seat93_6083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 23 (tr a (-3,7)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3775 fit),
    True.intro⟩

theorem seat93_6085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-3,8)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,9)) (t:=(2,12)) (children:=[(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3690 fit),
    True.intro⟩

theorem seat93_6257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-5,7)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-5,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6256 fit),
    True.intro⟩

theorem seat93_6263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 23 (tr a (-1,7)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3782 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3727 fit),
    True.intro⟩

theorem seat93_6265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-2,7)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4167 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4260 fit),
    True.intro⟩

theorem seat93_6289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-4,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6272 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6287 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6288 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6092 fit),
    True.intro⟩

theorem seat93_6291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-6,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-5,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6256 fit),
    True.intro⟩

theorem seat93_6607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 23 (tr a (-8,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-8,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6490 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6606 fit),
    True.intro⟩

theorem seat93_6634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,11⟩) :
    Win n 23 (tr a (-6,4)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-6,4)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6623 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6632 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6633 fit),
    True.intro⟩

theorem seat93_6644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 23 (tr a (-2,6)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(6,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6637 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6642 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6287 fit),
    True.intro⟩

theorem seat93_6649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,12⟩) :
    Win n 23 (tr a (-7,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-7,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4405 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4564 fit),
    True.intro⟩

theorem seat93_6668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,12⟩) :
    Win n 23 (tr a (-3,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-3,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6665 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6666 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6667 fit),
    True.intro⟩

theorem seat93_6670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 23 (tr a (-5,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-5,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4397 fit),
    True.intro⟩

theorem seat93_6685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 23 (tr a (-2,7)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(-5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3682 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6683 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6684 fit),
    True.intro⟩

theorem seat93_6690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 23 (tr a (-3,9)) (tr a (-8,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-3,9)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4577 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4672 fit),
    True.intro⟩

theorem seat93_6702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 23 (tr a (-3,11)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-3,11)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6699 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6700 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6701 fit),
    True.intro⟩

theorem seat93_6717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,15⟩) :
    Win n 23 (tr a (-4,11)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-4,11)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,10,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5948 fit),
    True.intro⟩

theorem seat93_6740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,15⟩) :
    Win n 23 (tr a (-4,11)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-4,11)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,10,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5948 fit),
    True.intro⟩

theorem seat93_6763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 23 (tr a (-3,9)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-3,9)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4577 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4672 fit),
    True.intro⟩

theorem seat93_6812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (-5,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-4,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6288 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6810 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6811 fit),
    True.intro⟩

theorem seat93_6930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (0,7)) (tr a (6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4168 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4180 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4167 fit),
    True.intro⟩

theorem seat93_6937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (-3,6)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6643 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6936 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6288 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6810 fit),
    True.intro⟩

theorem seat93_6999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,12⟩) :
    Win n 23 (tr a (-8,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-8,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6942 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6998 fit),
    True.intro⟩

theorem seat93_7179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,10⟩) :
    Win n 23 (tr a (-10,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-10,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7000 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7178 fit),
    True.intro⟩

theorem seat93_7221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,13,13⟩) :
    Win n 23 (tr a (-1,6)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(-4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2218 fit),
    True.intro⟩

theorem seat93_7229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-1,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7226 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7228 fit),
    True.intro⟩

theorem seat93_7241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 23 (tr a (0,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2599 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3682 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3684 fit),
    True.intro⟩

theorem seat93_7245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (0,7)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7226 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7228 fit),
    True.intro⟩

theorem seat93_7248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-2,7)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7247 fit),
    True.intro⟩

theorem seat93_7253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (-1,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1458 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    True.intro⟩

theorem seat93_7255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-3,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7247 fit),
    True.intro⟩

theorem seat93_7274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 23 (tr a (-1,7)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(-3,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7260 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7273 fit),
    True.intro⟩

theorem seat93_7279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 23 (tr a (-2,7)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(-4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7226 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7227 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7278 fit),
    True.intro⟩

theorem seat93_7311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 23 (tr a (-3,9)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-3,9)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4577 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4672 fit),
    True.intro⟩

theorem seat93_7317 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 23 (tr a (-2,9)) (tr a (-3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=22) (u:=(-2,9)) (t:=(2,12)) (children:=[(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3690 fit),
    True.intro⟩

theorem seat93_7326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-2,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4235 fit),
    True.intro⟩

theorem seat93_7332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 23 (tr a (-2,7)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2229 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7247 fit),
    True.intro⟩

theorem seat93_7336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 23 (tr a (-4,7)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-4,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7335 fit),
    True.intro⟩

theorem seat93_7350 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 23 (tr a (-3,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7334 fit),
    True.intro⟩

theorem seat93_7352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 23 (tr a (-5,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-4,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7335 fit),
    True.intro⟩

theorem seat93_7391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,12⟩) :
    Win n 23 (tr a (-2,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-2,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7370 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7383 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7390 fit),
    True.intro⟩

theorem seat93_7405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,12⟩) :
    Win n 23 (tr a (-4,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-4,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7396 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7404 fit),
    True.intro⟩

theorem seat93_7421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 23 (tr a (-2,6)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(-5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2228 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4195 fit),
    True.intro⟩

theorem seat93_7427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,12⟩) :
    Win n 23 (tr a (-4,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-4,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7396 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7404 fit),
    True.intro⟩

theorem seat93_7430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (0,6)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4168 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4180 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4167 fit),
    True.intro⟩

theorem seat93_7444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 23 (tr a (-6,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-6,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7434 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7443 fit),
    True.intro⟩

theorem seat93_7461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (-4,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7459 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7460 fit),
    True.intro⟩

theorem seat93_7474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 23 (tr a (-6,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-6,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7434 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7443 fit),
    True.intro⟩

theorem seat93_7479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 23 (tr a (-2,6)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7477 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7478 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7347 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7459 fit),
    True.intro⟩

theorem seat93_7483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,12⟩) :
    Win n 23 (tr a (-8,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-8,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6942 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6998 fit),
    True.intro⟩

#print axioms seat93_7483

end OMA.S_oeis_a225551.SolUpper93
