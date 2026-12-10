import U92Receivers
import U93Rows1501
import U93Rows1700
import U93Rows1800
import U93Rows1900
import U93Rows2000
import U93Rows2001
import U93Rows2100
import U93Rows2101
import U93Rows2200
import U93Rows2300

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 24 (tr a (-4,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-4,4)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_402 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_448 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_473 fit),
    True.intro⟩

theorem seat93_485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 24 (tr a (-3,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_484 fit),
    True.intro⟩

theorem seat93_497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 24 (tr a (-2,6)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_484 fit),
    True.intro⟩

theorem seat93_530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 24 (tr a (-2,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,8)) (t:=(4,11)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_527 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_529 fit),
    True.intro⟩

theorem seat93_550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,11⟩) :
    Win n 24 (tr a (-6,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-5,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_535 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_549 fit),
    True.intro⟩

theorem seat93_566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 24 (tr a (-3,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_560 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_525 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_565 fit),
    True.intro⟩

theorem seat93_577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,11⟩) :
    Win n 24 (tr a (-5,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_576 fit),
    True.intro⟩

theorem seat93_2303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-2,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1348 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2295 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2302 fit),
    True.intro⟩

theorem seat93_2598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-1,6)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1348 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2295 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2302 fit),
    True.intro⟩

theorem seat93_3650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(4,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3647 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    True.intro⟩

theorem seat93_3680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(-6,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3669 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3679 fit),
    True.intro⟩

theorem seat93_3688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,13,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (-4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(-4,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3647 fit),
    True.intro⟩

theorem seat93_3724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-2,6)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3723 fit),
    True.intro⟩

theorem seat93_3787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (-4,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3780 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3786 fit),
    True.intro⟩

theorem seat93_4075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 24 (tr a (-1,4)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=23) (u:=(-1,4)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4032 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4074 fit),
    True.intro⟩

theorem seat93_4103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 24 (tr a (-1,5)) (tr a (6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(6,10)) (children:=[(-1,8),(-1,9),(0,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4101 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_482 fit),
    True.intro⟩

theorem seat93_4104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 24 (tr a (-1,5)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(6,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4101 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_482 fit),
    True.intro⟩

theorem seat93_4182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (-1,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4166 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3694 fit),
    True.intro⟩

theorem seat93_4183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-3,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3723 fit),
    True.intro⟩

theorem seat93_4185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (0,6)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4166 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3694 fit),
    True.intro⟩

theorem seat93_4209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(5,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4201 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4208 fit),
    True.intro⟩

theorem seat93_4232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (-7,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(-7,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4231 fit),
    True.intro⟩

theorem seat93_4238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(-5,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4208 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4201 fit),
    True.intro⟩

theorem seat93_4251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(3,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4249 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4250 fit),
    True.intro⟩

theorem seat93_4255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,8)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(3,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4249 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4250 fit),
    True.intro⟩

theorem seat93_4305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-4,6)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4304 fit),
    True.intro⟩

theorem seat93_4402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-3,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4261 fit),
    True.intro⟩

theorem seat93_4403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-5,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4304 fit),
    True.intro⟩

theorem seat93_4570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,8)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(4,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3647 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    True.intro⟩

theorem seat93_4674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 24 (tr a (-2,8)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,9)) (t:=(-6,12)) (children:=[(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3647 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4572 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4673 fit),
    True.intro⟩

theorem seat93_4781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,9)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(2,12)) (children:=[(-1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4780 fit),
    True.intro⟩

theorem seat93_4790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 24 (tr a (-2,9)) (tr a (-1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,9)) (t:=(-2,12)) (children:=[(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4789 fit),
    True.intro⟩

theorem seat93_5018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-7,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(1,13)) (children:=[(-1,10),(-1,12),(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5012 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5017 fit),
    True.intro⟩

theorem seat93_5950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-7,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_5958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (-3,11)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-2,11)) (t:=(3,13)) (children:=[(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5957 fit),
    True.intro⟩

theorem seat93_5961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (0,9)) (tr a (6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(5,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4201 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4208 fit),
    True.intro⟩

theorem seat93_5976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5964 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5965 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5974 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5975 fit),
    True.intro⟩

theorem seat93_5977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_5980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-9,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(1,13)) (children:=[(-1,10),(-1,12),(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5012 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5017 fit),
    True.intro⟩

theorem seat93_5981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-9,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_5990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,9)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(3,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4249 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4250 fit),
    True.intro⟩

theorem seat93_6064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(-4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5993 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6047 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6062 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6063 fit),
    True.intro⟩

theorem seat93_6065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_6076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,9)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(2,12)) (children:=[(-1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4780 fit),
    True.intro⟩

theorem seat93_6262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (-3,6)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3780 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3786 fit),
    True.intro⟩

theorem seat93_6267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-4,6)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4304 fit),
    True.intro⟩

theorem seat93_6292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (-6,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-5,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6271 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6289 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6291 fit),
    True.intro⟩

theorem seat93_6646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 24 (tr a (-4,5)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6644 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6289 fit),
    True.intro⟩

theorem seat93_6686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (0,8)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(5,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4201 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4208 fit),
    True.intro⟩

theorem seat93_6691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 24 (tr a (-2,8)) (tr a (-7,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,9)) (t:=(-7,12)) (children:=[(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6688 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6689 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6690 fit),
    True.intro⟩

theorem seat93_6695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (-2,8)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,9)) (t:=(3,12)) (children:=[(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4577 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6694 fit),
    True.intro⟩

theorem seat93_6703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_6706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-8,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(1,13)) (children:=[(-1,10),(-1,12),(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5012 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5017 fit),
    True.intro⟩

theorem seat93_6707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-8,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_6710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,9)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(4,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3647 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3649 fit),
    True.intro⟩

theorem seat93_6718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(-5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6713 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6714 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6717 fit),
    True.intro⟩

theorem seat93_6719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_6721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (-1,10)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-2,11)) (t:=(3,13)) (children:=[(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5957 fit),
    True.intro⟩

theorem seat93_6728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 24 (tr a (0,9)) (tr a (7,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(6,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3669 fit),
    True.intro⟩

theorem seat93_6741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6732 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6739 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6740 fit),
    True.intro⟩

theorem seat93_6742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_6745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-10,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(1,13)) (children:=[(-1,10),(-1,12),(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5012 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5017 fit),
    True.intro⟩

theorem seat93_6746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,15⟩) :
    Win n 24 (tr a (-3,11)) (tr a (-10,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=23) (u:=(-3,11)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5949 fit),
    True.intro⟩

theorem seat93_6764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 24 (tr a (-2,8)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,9)) (t:=(-5,12)) (children:=[(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4249 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6758 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6763 fit),
    True.intro⟩

theorem seat93_6923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-6,6)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-6,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6290 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6922 fit),
    True.intro⟩

theorem seat93_6929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-2,6)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4261 fit),
    True.intro⟩

theorem seat93_6938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 24 (tr a (-5,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6645 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6937 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6812 fit),
    True.intro⟩

theorem seat93_6939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-7,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-6,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6290 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6922 fit),
    True.intro⟩

theorem seat93_7180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,12⟩) :
    Win n 24 (tr a (-9,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-9,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6941 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7179 fit),
    True.intro⟩

theorem seat93_7230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-1,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7220 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7221 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7229 fit),
    True.intro⟩

theorem seat93_7239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (0,6)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7220 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7221 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7229 fit),
    True.intro⟩

theorem seat93_7244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-1,6)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7241 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7243 fit),
    True.intro⟩

theorem seat93_7256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-3,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7252 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7255 fit),
    True.intro⟩

theorem seat93_7287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,13,13⟩) :
    Win n 24 (tr a (-1,8)) (tr a (-3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(-3,12)) (children:=[(-1,11),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4249 fit),
    True.intro⟩

theorem seat93_7293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,12,13⟩) :
    Win n 24 (tr a (0,8)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(0,9)) (t:=(2,12)) (children:=[(-1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4780 fit),
    True.intro⟩

theorem seat93_7312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 24 (tr a (-2,8)) (tr a (-4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,9)) (t:=(-4,12)) (children:=[(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7310 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7311 fit),
    True.intro⟩

theorem seat93_7318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 24 (tr a (-1,9)) (tr a (-3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-1,9)) (t:=(-2,12)) (children:=[(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7317 fit),
    True.intro⟩

theorem seat93_7321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 24 (tr a (-1,9)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=23) (u:=(-2,10)) (t:=(1,13)) (children:=[(-1,12),(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7320 fit),
    True.intro⟩

theorem seat93_7330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-3,6)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7329 fit),
    True.intro⟩

theorem seat93_7341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-2,6)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7252 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7255 fit),
    True.intro⟩

theorem seat93_7344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-3,6)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7329 fit),
    True.intro⟩

theorem seat93_7353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (-5,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_720 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7352 fit),
    True.intro⟩

theorem seat93_7393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 24 (tr a (0,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(0,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4166 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2298 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3694 fit),
    True.intro⟩

theorem seat93_7394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-2,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7241 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7243 fit),
    True.intro⟩

theorem seat93_7422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,13,13⟩) :
    Win n 24 (tr a (-1,6)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(-4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7224 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7241 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7421 fit),
    True.intro⟩

theorem seat93_7431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-2,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7429 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7430 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7326 fit),
    True.intro⟩

theorem seat93_7432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-4,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7329 fit),
    True.intro⟩

theorem seat93_7463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-5,6)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-5,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7462 fit),
    True.intro⟩

theorem seat93_7469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-1,6)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7429 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7430 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7326 fit),
    True.intro⟩

theorem seat93_7480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 24 (tr a (-4,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-3,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_720 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7461 fit),
    True.intro⟩

theorem seat93_7481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 24 (tr a (-6,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-5,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7462 fit),
    True.intro⟩

#print axioms seat93_7481

end OMA.S_oeis_a225551.SolUpper93
