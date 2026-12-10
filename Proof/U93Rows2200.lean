import U92Receivers
import U93Rows1501
import U93Rows1600
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801
import U93Rows1900
import U93Rows1901
import U93Rows2000
import U93Rows2001
import U93Rows2100
import U93Rows2101

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 22 (tr a (-2,5)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,6)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_299 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_381 fit),
    True.intro⟩

theorem seat93_473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 22 (tr a (-5,4)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_401 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_472 fit),
    True.intro⟩

theorem seat93_480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 22 (tr a (-1,7)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,7)) (t:=(4,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_397 fit),
    True.intro⟩

theorem seat93_495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,10⟩) :
    Win n 22 (tr a (-5,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_484 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_494 fit),
    True.intro⟩

theorem seat93_514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 22 (tr a (-2,7)) (tr a (-1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,7)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_513 fit),
    True.intro⟩

theorem seat93_518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_517 fit),
    True.intro⟩

theorem seat93_519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 22 (tr a (-1,8)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_517 fit),
    True.intro⟩

theorem seat93_521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 22 (tr a (-2,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,7)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_513 fit),
    True.intro⟩

theorem seat93_524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 22 (tr a (-3,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_522 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_523 fit),
    True.intro⟩

theorem seat93_526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_517 fit),
    True.intro⟩

theorem seat93_534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 22 (tr a (-4,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,8)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_891 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_532 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_533 fit),
    True.intro⟩

theorem seat93_539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,11⟩) :
    Win n 22 (tr a (-4,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_484 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_494 fit),
    True.intro⟩

theorem seat93_542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 22 (tr a (-5,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_401 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_472 fit),
    True.intro⟩

theorem seat93_548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 22 (tr a (-4,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_522 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_523 fit),
    True.intro⟩

theorem seat93_560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,11⟩) :
    Win n 22 (tr a (-1,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,7)) (t:=(4,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_397 fit),
    True.intro⟩

theorem seat93_561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_517 fit),
    True.intro⟩

theorem seat93_562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 22 (tr a (-1,8)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_517 fit),
    True.intro⟩

theorem seat93_599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 22 (tr a (-5,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_401 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_472 fit),
    True.intro⟩

theorem seat93_1347 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 22 (tr a (-2,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1342 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1346 fit),
    True.intro⟩

theorem seat93_2218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,12,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(-5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2217 fit),
    True.intro⟩

theorem seat93_2294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(3,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2293 fit),
    True.intro⟩

theorem seat93_2300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(3,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2293 fit),
    True.intro⟩

theorem seat93_2596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 22 (tr a (-4,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2595 fit),
    True.intro⟩

theorem seat93_2720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,7)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-5,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2607 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2719 fit),
    True.intro⟩

theorem seat93_2792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,8)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(2,11)) (children:=[(-1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2791 fit),
    True.intro⟩

theorem seat93_2799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,11,12⟩) :
    Win n 22 (tr a (-2,8)) (tr a (-1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2798 fit),
    True.intro⟩

theorem seat93_3641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(-5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2977 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2978 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3640 fit),
    True.intro⟩

theorem seat93_3646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_3649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 22 (tr a (-1,9)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,10)) (t:=(3,12)) (children:=[(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3648 fit),
    True.intro⟩

theorem seat93_3661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,8)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(4,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    True.intro⟩

theorem seat93_3668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_3677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-8,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3673 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3676 fit),
    True.intro⟩

theorem seat93_3678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-8,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_3682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,12,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(-4,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    True.intro⟩

theorem seat93_3689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,8)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(2,11)) (children:=[(-1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2791 fit),
    True.intro⟩

theorem seat93_3727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 22 (tr a (-2,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(3,11)) (children:=[(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3726 fit),
    True.intro⟩

theorem seat93_3779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 22 (tr a (-4,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2595 fit),
    True.intro⟩

theorem seat93_3782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (0,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1662 fit),
    True.intro⟩

theorem seat93_4023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 22 (tr a (-6,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-6,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4022 fit),
    True.intro⟩

theorem seat93_4073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 22 (tr a (-3,4)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=21) (u:=(-3,4)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4039 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4064 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4069 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4072 fit),
    True.intro⟩

theorem seat93_4099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 22 (tr a (-1,4)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=21) (u:=(-1,5)) (t:=(5,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_71 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_392 fit),
    True.intro⟩

theorem seat93_4102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 22 (tr a (-1,6)) (tr a (-7,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,6)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_299 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_381 fit),
    True.intro⟩

theorem seat93_4109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 22 (tr a (-1,6)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,6)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_299 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_381 fit),
    True.intro⟩

theorem seat93_4119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 22 (tr a (-3,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_522 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_523 fit),
    True.intro⟩

theorem seat93_4151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 22 (tr a (-1,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4138 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4150 fit),
    True.intro⟩

theorem seat93_4167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(4,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    True.intro⟩

theorem seat93_4180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(-6,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4179 fit),
    True.intro⟩

theorem seat93_4186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(4,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    True.intro⟩

theorem seat93_4195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,7)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-6,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4194 fit),
    True.intro⟩

theorem seat93_4199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-7,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3673 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3676 fit),
    True.intro⟩

theorem seat93_4200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-7,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_4207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,10)) (t:=(3,12)) (children:=[(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3648 fit),
    True.intro⟩

theorem seat93_4210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (0,8)) (tr a (6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1662 fit),
    True.intro⟩

theorem seat93_4225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4224 fit),
    True.intro⟩

theorem seat93_4226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_4229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-9,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3673 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3676 fit),
    True.intro⟩

theorem seat93_4230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-9,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_4239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,8)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(3,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2293 fit),
    True.intro⟩

theorem seat93_4247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(-4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4242 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4243 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4244 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4246 fit),
    True.intro⟩

theorem seat93_4248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_4309 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,10⟩) :
    Win n 22 (tr a (-4,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_396 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_484 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_494 fit),
    True.intro⟩

theorem seat93_4333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 22 (tr a (-4,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4328 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4332 fit),
    True.intro⟩

theorem seat93_4399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 22 (tr a (-3,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4328 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4332 fit),
    True.intro⟩

theorem seat93_4422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 22 (tr a (-6,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4421 fit),
    True.intro⟩

theorem seat93_4571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,8)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-5,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2607 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2719 fit),
    True.intro⟩

theorem seat93_4576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 22 (tr a (-3,9)) (tr a (-7,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,9)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4575 fit),
    True.intro⟩

theorem seat93_4578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 22 (tr a (-2,9)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,10)) (t:=(3,12)) (children:=[(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3648 fit),
    True.intro⟩

theorem seat93_4778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(-3,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4677 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4777 fit),
    True.intro⟩

theorem seat93_4779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (-4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_4788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-3,9)) (tr a (-3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,9)) (t:=(-2,11)) (children:=[(-1,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4787 fit),
    True.intro⟩

theorem seat93_5011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (-6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_5013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-3,12)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_5017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (1,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,10)) (t:=(1,13)) (children:=[(0,9),(0,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5015 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5016 fit),
    True.intro⟩

theorem seat93_5020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_5186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,10)) (t:=(3,12)) (children:=[(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3648 fit),
    True.intro⟩

theorem seat93_5948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,10,15⟩) :
    Win n 22 (tr a (-5,11)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-5,11)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5187 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,9,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5947 fit),
    True.intro⟩

theorem seat93_5952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_5956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,11)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5953 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5954 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5955 fit),
    True.intro⟩

theorem seat93_5963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_5973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,11)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5972 fit),
    True.intro⟩

theorem seat93_5979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (-8,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_5992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (-4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,11)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6046 fit),
    True.intro⟩

theorem seat93_6062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 22 (tr a (-4,11)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-4,11)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6049 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6061 fit),
    True.intro⟩

theorem seat93_6092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 22 (tr a (-4,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,8)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6088 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6089 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6091 fit),
    True.intro⟩

theorem seat93_6270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 22 (tr a (-6,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-6,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4022 fit),
    True.intro⟩

theorem seat93_6287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(5,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6281 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6282 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6286 fit),
    True.intro⟩

theorem seat93_6490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 22 (tr a (-7,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-7,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6294 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6489 fit),
    True.intro⟩

theorem seat93_6606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 22 (tr a (-9,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=21) (u:=(-9,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6492 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6605 fit),
    True.intro⟩

theorem seat93_6632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,11⟩) :
    Win n 22 (tr a (-5,4)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,5)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6624 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6631 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3793 fit),
    True.intro⟩

theorem seat93_6633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 22 (tr a (-7,4)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-6,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4022 fit),
    True.intro⟩

theorem seat93_6635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,11⟩) :
    Win n 22 (tr a (-4,5)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,5)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6624 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6631 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3793 fit),
    True.intro⟩

theorem seat93_6642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 22 (tr a (0,7)) (tr a (7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(7,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6641 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6281 fit),
    True.intro⟩

theorem seat93_6647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 22 (tr a (-5,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4421 fit),
    True.intro⟩

theorem seat93_6666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 22 (tr a (-2,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4138 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4150 fit),
    True.intro⟩

theorem seat93_6684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-3,7)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-6,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4194 fit),
    True.intro⟩

theorem seat93_6687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,8)) (tr a (-7,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-6,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4194 fit),
    True.intro⟩

theorem seat93_6689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 22 (tr a (-3,9)) (tr a (-8,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,9)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4575 fit),
    True.intro⟩

theorem seat93_6698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 22 (tr a (-4,11)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-3,10)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3645 fit),
    True.intro⟩

theorem seat93_6705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (-7,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (-5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,11)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6046 fit),
    True.intro⟩

theorem seat93_6716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 22 (tr a (-4,11)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-4,11)) (t:=(1,12)) (children:=[(-1,9),(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6049 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6061 fit),
    True.intro⟩

theorem seat93_6730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (7,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-3,11)) (tr a (5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,11)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6733 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6734 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5210 fit),
    True.intro⟩

theorem seat93_6739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 22 (tr a (-4,11)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-4,11)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6735 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6738 fit),
    True.intro⟩

theorem seat93_6744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-2,11)) (tr a (-9,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,8)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-4,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2791 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6756 fit),
    True.intro⟩

theorem seat93_6762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-3,9)) (tr a (-6,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,9)) (t:=(-5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2230 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6759 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6761 fit),
    True.intro⟩

theorem seat93_6769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 22 (tr a (-3,10)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=21) (u:=(-2,11)) (t:=(1,13)) (children:=[(0,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5010 fit),
    True.intro⟩

theorem seat93_6810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (-3,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(4,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4175 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6774 fit),
    True.intro⟩

theorem seat93_6922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 22 (tr a (-7,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-7,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6813 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6921 fit),
    True.intro⟩

theorem seat93_6936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(6,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4175 fit),
    True.intro⟩

theorem seat93_6948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,12⟩) :
    Win n 22 (tr a (-7,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-6,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6943 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6946 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6947 fit),
    True.intro⟩

theorem seat93_6998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 22 (tr a (-9,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=21) (u:=(-9,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6949 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6997 fit),
    True.intro⟩

theorem seat93_7124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 22 (tr a (-9,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=21) (u:=(-9,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6949 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7123 fit),
    True.intro⟩

theorem seat93_7178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,9⟩) :
    Win n 22 (tr a (-11,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=21) (u:=(-11,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7126 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7177 fit),
    True.intro⟩

theorem seat93_7198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 22 (tr a (-1,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7192 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7197 fit),
    True.intro⟩

theorem seat93_7227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,12,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(-3,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2293 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    True.intro⟩

theorem seat93_7237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 22 (tr a (-3,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7231 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7236 fit),
    True.intro⟩

theorem seat93_7251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 22 (tr a (-3,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7231 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7236 fit),
    True.intro⟩

theorem seat93_7260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (0,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(2,11)) (children:=[(-1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2791 fit),
    True.intro⟩

theorem seat93_7273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,7)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-4,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2791 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6756 fit),
    True.intro⟩

theorem seat93_7278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-3,7)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-5,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2607 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2719 fit),
    True.intro⟩

theorem seat93_7286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,12⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7285 fit),
    True.intro⟩

theorem seat93_7289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 22 (tr a (-1,8)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,9)) (t:=(1,12)) (children:=[(-1,11),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4250 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7288 fit),
    True.intro⟩

theorem seat93_7305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-2,8)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(-3,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7299 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7304 fit),
    True.intro⟩

theorem seat93_7310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-3,9)) (tr a (-5,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-3,9)) (t:=(-4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2722 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7307 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7309 fit),
    True.intro⟩

theorem seat93_7334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 22 (tr a (-3,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(3,11)) (children:=[(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3726 fit),
    True.intro⟩

#print axioms seat93_7334

end OMA.S_oeis_a225551.SolUpper93
